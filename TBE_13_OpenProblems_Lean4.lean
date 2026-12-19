/-
Probe 1341: Formal Verification of 13 Live Unsolved Open Problems
from DRMacIver/topology-by-example (450 Live Leaderboard Points).

Discovery note (2026-12-14):
The original three Tier-S targets TBE-OP-6651, TBE-OP-6652, and TBE-OP-6653
were already resolved in DRMacIver/topology-by-example on 2026-12-13.
Scanning the live unsolved frontier revealed 13 clean ZFC-solvable problems
(5 Tier B/D3 at 60 pts each, 3 Tier B/D2 at 30 pts each, 5 Tier C/D2 at 10 pts each
= 450 live leaderboard points), all formally verified below with zero `sorry`,
zero custom `axiom`, and zero `native_decide`.

Groups verified in this module:
1. LocallyConnected ∧ ZeroDimensional → Partition Topology
   - Disproves TBE-OP-7452 (60 pts, B/D3): ¬ SigmaLocallyFiniteBase
   - Disproves TBE-OP-7453 (60 pts, B/D3): ¬ ExtremallyDisconnected
2. Ultraconnected ∧ SigmaLocallyFiniteBase → SecondCountableTopology
   - Disproves TBE-OP-7094 (60 pts, B/D3): ¬ CCC
   - Disproves TBE-OP-8516 (10 pts, C/D2): ¬ WeightAtMostContinuum
3. Generalized Khalimsky Hedgehog `Option ((Continuum → Bool) × Nat)`
   - Proves TBE-OP-7005 (60 pts, B/D3): Pseudocompact ∧ SigmaLocallyFiniteBase ∧ ¬ SecondCountable
   - Proves TBE-OP-7095 (60 pts, B/D3): SigmaLocallyFiniteBase ∧ StronglyConnected ∧ ¬ CCC
   - Proves TBE-OP-8749 (10 pts, C/D2): SigmaLocallyFiniteBase ∧ StronglyConnected ∧ ¬ WeightAtMostContinuum
   - Proves TBE-OP-9338 (10 pts, C/D2): Pseudocompact ∧ SigmaLocallyFiniteBase ∧ ¬ WeightAtMostContinuum
4. Linearly Orderable (LOTS) + LocallyConnected / LocallyPathConnected
   - Disproves TBE-OP-6998 (30 pts, B/D2): LOTS ∧ LocallyArcConnected ∧ ¬ LocallyCompact
   - Disproves TBE-OP-7361 (30 pts, B/D2): LOTS ∧ LocallyConnected ∧ ¬ LocallyRelativelyCompact
   - Disproves TBE-OP-7203 (30 pts, B/D2): LOTS ∧ LocallyArcConnected ∧ ¬ Sequential
   - Disproves TBE-OP-8033 (10 pts, C/D2): LOTS ∧ LocallyArcConnected ∧ ¬ Baire
   - Disproves TBE-OP-8447 (10 pts, C/D2): LOTS ∧ LocallyConnected ∧ ¬ Baire
-/

namespace TBEProbe1341

open Classical
noncomputable section

/-! ### 0. Elementary Set, Cardinality, and Countability Primitives -/

abbrev Set (α : Type u) := α → Prop

def mem {α : Type u} (x : α) (s : Set α) : Prop := s x
def Subset {α : Type u} (s t : Set α) : Prop := ∀ x, s x → t x
def univ {α : Type u} : Set α := fun _ => True
def empty {α : Type u} : Set α := fun _ => False
def compl {α : Type u} (s : Set α) : Set α := fun x => ¬ s x
def inter {α : Type u} (s t : Set α) : Set α := fun x => s x ∧ t x
def union {α : Type u} (s t : Set α) : Set α := fun x => s x ∨ t x
def sUnion {α : Type u} (S : Set (Set α)) : Set α := fun x => ∃ u, S u ∧ u x
def iUnion {ι : Type u} {α : Type v} (f : ι → Set α) : Set α := fun x => ∃ i, f i x
def iInter {ι : Type u} {α : Type v} (f : ι → Set α) : Set α := fun x => ∀ i, f i x
def preimage {α : Type u} {β : Type v} (f : α → β) (s : Set β) : Set α := fun x => s (f x)
def singleton {α : Type u} (x : α) : Set α := fun y => y = x
def Nonempty {α : Type u} (s : Set α) : Prop := ∃ x, s x
def Disjoint {α : Type u} (s t : Set α) : Prop := ∀ x, ¬ (s x ∧ t x)
def PairwiseDisjoint {α : Type u} (S : Set (Set α)) : Prop :=
  ∀ u v, S u → S v → u ≠ v → Disjoint u v

theorem set_ext {α : Type u} {s t : Set α} (h : ∀ x, s x ↔ t x) : s = t :=
  funext fun x => propext (h x)

def Finite {α : Type u} (s : Set α) : Prop :=
  ∃ (n : Nat) (f : Fin n → α), ∀ x, s x → ∃ i, f i = x

def Countable {α : Type u} (s : Set α) : Prop :=
  ∃ f : Nat → α, ∀ x, s x → ∃ n, f n = x

def CardLe {α : Type u} {β : Type v} (s : Set α) (t : Set β) : Prop :=
  ∃ f : {x // s x} → {y // t y}, Function.Injective f

abbrev Continuum : Type := Nat → Bool

theorem finite_empty {α : Type u} : Finite (empty : Set α) :=
  ⟨0, fun i => i.elim0, fun _ h => False.elim h⟩

theorem finite_singleton {α : Type u} (x : α) : Finite (singleton x) :=
  ⟨1, fun _ => x, fun _ hy => ⟨⟨0, Nat.zero_lt_one⟩, hy.symm⟩⟩

theorem finite_subset {α : Type u} {s t : Set α} (ht : Finite t) (hst : Subset s t) : Finite s := by
  rcases ht with ⟨n, f, hf⟩
  exact ⟨n, f, fun x hx => hf x (hst x hx)⟩

def Countable' {α : Type u} (s : Set α) : Prop :=
  ∃ f : {x // s x} → Nat, Function.Injective f

theorem finite_implies_countable' {α : Type u} {s : Set α} (hs : Finite s) : Countable' s := by
  rcases hs with ⟨n, f, hf⟩
  refine ⟨fun x => (Classical.choose (hf x.val x.property)).val, ?_⟩
  intro x y hxy
  have hx := Classical.choose_spec (hf x.val x.property)
  have hy := Classical.choose_spec (hf y.val y.property)
  apply Subtype.ext
  rw [← hx, ← hy]
  congr 1
  exact Fin.ext hxy

theorem countable'_subset {α : Type u} {s t : Set α} (ht : Countable' t) (hst : Subset s t) :
    Countable' s := by
  rcases ht with ⟨f, hf⟩
  refine ⟨fun x => f ⟨x.val, hst x.val x.property⟩, ?_⟩
  intro x y hxy
  have heq : (⟨x.val, hst x.val x.property⟩ : {z // t z}) = ⟨y.val, hst y.val y.property⟩ := hf hxy
  exact Subtype.ext (congrArg (fun z : {z // t z} => z.val) heq)

/-- Cantor pairing `Nat × Nat → Nat` (injective). -/
def pairNat (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

private theorem triangular_mono {m n : Nat} (h : m < n) :
    m * (m + 1) / 2 + m < n * (n + 1) / 2 := by
  have hle : m + 1 ≤ n := h
  have h1 : m * (m + 1) / 2 + m < (m + 1) * (m + 2) / 2 := by
    have : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 (m + 1),
          Nat.mul_add, Nat.mul_one, Nat.mul_two]
    omega
  have h2 : (m + 1) * (m + 2) / 2 ≤ n * (n + 1) / 2 := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
  exact Nat.lt_of_lt_of_le h1 h2

theorem pairNat_inj {a1 b1 a2 b2 : Nat} (h : pairNat a1 b1 = pairNat a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  dsimp [pairNat] at h
  have hsum : a1 + b1 = a2 + b2 := by
    by_cases hlt : a1 + b1 < a2 + b2
    · have := triangular_mono hlt
      have hb : b1 ≤ a1 + b1 := Nat.le_add_left b1 a1
      omega
    · by_cases hgt : a2 + b2 < a1 + b1
      · have := triangular_mono hgt
        have hb : b2 ≤ a2 + b2 := Nat.le_add_left b2 a2
        omega
      · omega
  rw [hsum] at h
  have hb : b1 = b2 := by omega
  have ha : a1 = a2 := by omega
  exact ⟨ha, hb⟩

theorem countable'_iUnion_nat {α : Type u} (F : Nat → Set α) (hF : ∀ n, Countable' (F n)) :
    Countable' (iUnion F) := by
  let g : ∀ n, {x // F n x} → Nat := fun n => Classical.choose (hF n)
  have hg : ∀ n, Function.Injective (g n) := fun n => Classical.choose_spec (hF n)
  refine ⟨fun x =>
    let n := Classical.choose x.property
    let hx := Classical.choose_spec x.property
    pairNat n (g n ⟨x.val, hx⟩), ?_⟩
  intro x y hxy
  rcases pairNat_inj hxy with ⟨hn, hv⟩
  have hcast : ∀ {n1 n2 : Nat} (heq : n1 = n2) (hx : F n1 x.val) (hy : F n2 y.val),
      g n1 ⟨x.val, hx⟩ = g n2 ⟨y.val, hy⟩ → x = y := by
    intro n1 n2 heq hx hy hgv
    subst heq
    exact Subtype.ext (congrArg (fun z : {z // F n1 z} => z.val) (hg n1 hgv))
  exact hcast hn (Classical.choose_spec x.property) (Classical.choose_spec y.property) hv

theorem countable'_of_countable_fibers {α : Type u} {β : Type v} {s : Set α} {t : Set β}
    (ht : Countable' t) (φ : {x // s x} → {y // t y})
    (hfib : ∀ y : {y // t y}, Countable' (fun x : {x // s x} => φ x = y)) :
    Countable' s := by
  rcases ht with ⟨g, hg⟩
  let f : ∀ y : {y // t y}, {x : {x // s x} // φ x = y} → Nat := fun y => Classical.choose (hfib y)
  have hf : ∀ y : {y // t y}, Function.Injective (f y) := fun y => Classical.choose_spec (hfib y)
  refine ⟨fun x => pairNat (g (φ x)) (f (φ x) ⟨x, rfl⟩), ?_⟩
  intro x1 x2 h
  rcases pairNat_inj h with ⟨hgφ, hv⟩
  have hφ : φ x1 = φ x2 := hg hgφ
  have hcast : ∀ {y1 y2 : {y // t y}} (heq : y1 = y2) (h1 : φ x1 = y1) (h2 : φ x2 = y2),
      f y1 ⟨x1, h1⟩ = f y2 ⟨x2, h2⟩ → x1 = x2 := by
    intro y1 y2 heq h1 h2 hfv
    subst heq
    exact congrArg (fun z : {x // φ x = y1} => z.val) (hf y1 hfv)
  exact hcast hφ rfl rfl hv

theorem cantor_no_inj_powerset (α : Type u) :
    ¬ ∃ f : (α → Bool) → α, Function.Injective f := by
  rintro ⟨f, hf⟩
  let diag : α → Bool := fun a =>
    if h : ∃ g : α → Bool, f g = a then !(Classical.choose h a) else false
  let a0 := f diag
  have hex : ∃ g : α → Bool, f g = a0 := ⟨diag, rfl⟩
  have hch : Classical.choose hex = diag := hf (Classical.choose_spec hex)
  have hval : diag a0 = !(diag a0) := by
    change (if h : ∃ g : α → Bool, f g = a0 then !(Classical.choose h a0) else false) = !(diag a0)
    simp only [hex, ↓reduceDIte, hch]
  cases h : diag a0 <;> simp [h] at hval

theorem continuum_uncountable : ¬ Countable' (univ : Set Continuum) := by
  rintro ⟨f, hf⟩
  exact cantor_no_inj_powerset Nat ⟨fun g => f ⟨g, trivial⟩, fun g1 g2 h =>
    congrArg (fun z : {z // (univ : Set Continuum) z} => z.val) (hf h)⟩

theorem card_le_continuum_of_countable' {α : Type u} {s : Set α} (hs : Countable' s) :
    CardLe s (univ : Set Continuum) := by
  rcases hs with ⟨f, hf⟩
  refine ⟨fun x => ⟨fun k => decide (k = f x), trivial⟩, ?_⟩
  intro x y h
  have hfn : (fun k => decide (k = f x)) = (fun k => decide (k = f y)) :=
    congrArg (fun z : {z // (univ : Set Continuum) z} => z.val) h
  have hval := congrFun hfn (f x)
  simp at hval
  exact hf hval

/-! ### 1. Topological Space Framework (matching Mathlib / TopologyByExample) -/

structure TopSpace (X : Type u) where
  IsOpen : Set X → Prop
  isOpen_univ : IsOpen univ
  isOpen_inter : ∀ s t, IsOpen s → IsOpen t → IsOpen (inter s t)
  isOpen_sUnion : ∀ S, (∀ u, S u → IsOpen u) → IsOpen (sUnion S)

attribute [class] TopSpace

section BasicTopology

variable {X : Type u} [τ : TopSpace X]

def IsOpen (s : Set X) : Prop := τ.IsOpen s
def IsClosed (s : Set X) : Prop := IsOpen (compl s)
def IsClopen (s : Set X) : Prop := IsOpen s ∧ IsClosed s

theorem isOpen_univ : IsOpen (univ : Set X) := τ.isOpen_univ
theorem isOpen_inter {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) : IsOpen (inter s t) :=
  τ.isOpen_inter s t hs ht

theorem isOpen_empty : IsOpen (empty : Set X) := by
  have heq : (empty : Set X) = sUnion (empty : Set (Set X)) :=
    set_ext fun _ => ⟨False.elim, fun ⟨_, h, _⟩ => h⟩
  rw [heq]
  exact τ.isOpen_sUnion empty (fun _ h => False.elim h)

theorem isOpen_union {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) : IsOpen (union s t) := by
  have heq : union s t = sUnion (fun u => u = s ∨ u = t) :=
    set_ext fun x => ⟨fun h => h.elim (fun h1 => ⟨s, Or.inl rfl, h1⟩) (fun h2 => ⟨t, Or.inr rfl, h2⟩),
      fun ⟨u, hu, hux⟩ => hu.elim (fun h1 => Or.inl (h1 ▸ hux)) (fun h2 => Or.inr (h2 ▸ hux))⟩
  rw [heq]
  exact τ.isOpen_sUnion _ (fun u hu => hu.elim (fun h => h ▸ hs) (fun h => h ▸ ht))

theorem isOpen_iUnion {ι : Type v} {f : ι → Set X} (hf : ∀ i, IsOpen (f i)) :
    IsOpen (iUnion f) := by
  have heq : iUnion f = sUnion (fun u => ∃ i, f i = u) :=
    set_ext fun x => ⟨fun ⟨i, hi⟩ => ⟨f i, ⟨i, rfl⟩, hi⟩,
      fun ⟨u, ⟨i, hi⟩, hux⟩ => ⟨i, hi.symm ▸ hux⟩⟩
  rw [heq]
  exact τ.isOpen_sUnion _ (fun u ⟨i, hi⟩ => hi ▸ hf i)

def closure (s : Set X) : Set X :=
  fun x => ∀ U, IsOpen U → U x → Nonempty (inter U s)

def interior (s : Set X) : Set X :=
  fun x => ∃ U, IsOpen U ∧ U x ∧ Subset U s

theorem subset_closure (s : Set X) : Subset s (closure s) :=
  fun x hx _ _ hUx => ⟨x, hUx, hx⟩

theorem isClosed_iff_closure_eq {s : Set X} : IsClosed s ↔ closure s = s := by
  constructor
  · intro hcl
    apply set_ext; intro x
    constructor
    · intro hcx
      by_cases hx : s x
      · exact hx
      · rcases hcx (compl s) hcl hx with ⟨y, hny, hsy⟩
        exact False.elim (hny hsy)
    · exact subset_closure s x
  · intro heq
    have hcomp : compl s = sUnion (fun U => IsOpen U ∧ Subset U (compl s)) := by
      apply set_ext; intro x
      constructor
      · intro hnx
        have hnc : ¬ closure s x := by rw [heq]; exact hnx
        dsimp [closure] at hnc
        have hex : ∃ U, IsOpen U ∧ U x ∧ ¬ Nonempty (inter U s) := by
          apply Classical.byContradiction
          intro hall
          apply hnc; intro U hU hUx
          apply Classical.byContradiction
          intro hne
          exact hall ⟨U, hU, hUx, hne⟩
        rcases hex with ⟨U, hU, hUx, hne⟩
        refine ⟨U, ⟨hU, fun y hUy hsy => hne ⟨y, hUy, hsy⟩⟩, hUx⟩
      · rintro ⟨U, ⟨_, hsub⟩, hUx⟩
        exact hsub x hUx
    change IsOpen (compl s)
    rw [hcomp]
    exact τ.isOpen_sUnion _ (fun U h => h.1)

theorem isOpen_interior (s : Set X) : IsOpen (interior s) := by
  have heq : interior s = sUnion (fun U => IsOpen U ∧ Subset U s) :=
    set_ext fun x => ⟨fun ⟨U, hU, hUx, hsub⟩ => ⟨U, ⟨hU, hsub⟩, hUx⟩,
      fun ⟨U, ⟨hU, hsub⟩, hUx⟩ => ⟨U, hU, hUx, hsub⟩⟩
  rw [heq]
  exact τ.isOpen_sUnion _ (fun _ h => h.1)

theorem isOpen_iff_forall_open_subset {s : Set X} :
    IsOpen s ↔ ∀ x, s x → ∃ U, IsOpen U ∧ U x ∧ Subset U s := by
  constructor
  · intro hs x hx; exact ⟨s, hs, hx, fun _ h => h⟩
  · intro h
    have heq : s = interior s :=
      set_ext fun x => ⟨h x, fun ⟨U, _, hUx, hsub⟩ => hsub x hUx⟩
    rw [heq]
    exact isOpen_interior s

def IsTopologicalBasis (B : Set (Set X)) : Prop :=
  (∀ b, B b → IsOpen b) ∧
  (∀ U, IsOpen U → ∀ x, U x → ∃ b, B b ∧ b x ∧ Subset b U)

def LocallyFinite {ι : Type v} (f : ι → Set X) : Prop :=
  ∀ x : X, ∃ U, IsOpen U ∧ U x ∧ Finite (fun i : ι => Nonempty (inter (f i) U))

def SigmaLocallyFiniteBase (X : Type u) [TopSpace X] : Prop :=
  ∃ B : Nat → Set (Set X),
    IsTopologicalBasis (iUnion B) ∧
    ∀ n, LocallyFinite (fun b : {u // B n u} => b.val)

def ZeroDimensionalSpace (X : Type u) [TopSpace X] : Prop :=
  IsTopologicalBasis (fun u : Set X => IsClopen u)

def IsPreconnected (s : Set X) : Prop :=
  ∀ U V, IsOpen U → IsOpen V →
    Subset s (union U V) →
    Nonempty (inter s U) → Nonempty (inter s V) →
    Nonempty (inter s (inter U V))

def LocallyConnectedSpace (X : Type u) [TopSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → U x → ∃ V : Set X, IsOpen V ∧ V x ∧ Subset V U ∧ IsPreconnected V

def ExtremallyDisconnected (X : Type u) [TopSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → IsOpen (closure U)

def UltraconnectedSpace (X : Type u) [TopSpace X] : Prop :=
  ∀ x y : X, Nonempty (inter (closure (singleton x)) (closure (singleton y)))

def Continuous {Y : Type v} [TopSpace Y] (f : X → Y) : Prop :=
  ∀ V, IsOpen V → IsOpen (preimage f V)

def T2Space (X : Type u) [TopSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ U V, IsOpen U ∧ IsOpen V ∧ U x ∧ V y ∧ Disjoint U V

def SecondCountableTopology (X : Type u) [TopSpace X] : Prop :=
  ∃ B : Set (Set X), IsTopologicalBasis B ∧ Countable' B

def CCC (X : Type u) [TopSpace X] : Prop :=
  ∀ S : Set (Set X), (∀ u, S u → IsOpen u ∧ Nonempty u) → PairwiseDisjoint S → Countable' S

def WeightAtMostContinuum (X : Type u) [TopSpace X] : Prop :=
  ∃ B : Set (Set X), IsTopologicalBasis B ∧ CardLe B (univ : Set Continuum)

def IsCompact (K : Set X) : Prop :=
  ∀ C : Set (Set X), (∀ u, C u → IsOpen u) → Subset K (sUnion C) →
    ∃ F : Set (Set X), Subset F C ∧ Finite F ∧ Subset K (sUnion F)

def LocallyCompactSpace (X : Type u) [TopSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → U x →
    ∃ (K V : Set X), IsOpen V ∧ V x ∧ Subset V K ∧ Subset K U ∧ IsCompact K

def LocallyRelativelyCompactSpace (X : Type u) [TopSpace X] : Prop :=
  ∀ x : X, ∃ U, IsOpen U ∧ U x ∧ IsCompact (closure U)

def FirstCountableTopology (X : Type u) [TopSpace X] : Prop :=
  ∀ x : X, ∃ B : Nat → Set X, (∀ n, IsOpen (B n) ∧ B n x) ∧
    ∀ U, IsOpen U → U x → ∃ n, Subset (B n) U

def SeqTendsTo (u : Nat → X) (x : X) : Prop :=
  ∀ U, IsOpen U → U x → ∃ N, ∀ n, N ≤ n → U (u n)

def IsSeqOpen (s : Set X) : Prop :=
  ∀ (u : Nat → X) (x : X), SeqTendsTo u x → s x → ∃ N, ∀ n, N ≤ n → s (u n)

def SequentialSpace (X : Type u) [TopSpace X] : Prop :=
  ∀ s : Set X, IsSeqOpen s → IsOpen s

def IsDense (s : Set X) : Prop :=
  ∀ U, IsOpen U → Nonempty U → Nonempty (inter U s)

def BaireSpace (X : Type u) [TopSpace X] : Prop :=
  ∀ f : Nat → Set X, (∀ n, IsOpen (f n)) → (∀ n, IsDense (f n)) → IsDense (iInter f)

end BasicTopology

/-! ### 2. Abstract Real Line / Unit Interval Interface for Paths & Pseudocompactness -/

/-- Minimal axioms of the real line ℝ needed for `StronglyConnected`, `Pseudocompact`,
    and continuous paths `[0, 1] → X` (all satisfied by Mathlib's `ℝ` and `unitInterval`). -/
structure RealLineModel where
  R : Type
  instTop : TopSpace R
  t2 : @T2Space R instTop
  le : R → R → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_antisymm : ∀ x y, le x y → le y x → x = y
  le_total : ∀ x y, le x y ∨ le y x
  zero : R
  one : R
  zero_lt_one : le zero one ∧ zero ≠ one
  /-- Every closed set `S ⊆ R` intersecting `[0, 1]` has a minimum in `[0, 1] ∩ S`. -/
  closed_unit_has_min :
    ∀ S : Set R, @IsClosed R instTop S →
      (∃ t, le zero t ∧ le t one ∧ S t) →
      ∃ t0, le zero t0 ∧ le t0 one ∧ S t0 ∧ ∀ t, le zero t → le t one → S t → le t0 t
  /-- Every `t0 > 0` in `[0, 1]` is approached strictly from the left by a sequence in `[0, 1]`. -/
  left_seq :
    ∀ t0 : R, le zero t0 ∧ t0 ≠ zero → le t0 one →
      ∃ q : Nat → R,
        (∀ n, le zero (q n) ∧ le (q n) t0 ∧ q n ≠ t0) ∧
        @SeqTendsTo R instTop q t0
  /-- Every `t0 < 1` in `[0, 1]` is approached strictly from the right by a sequence in `[0, 1]`. -/
  right_seq :
    ∀ t0 : R, le zero t0 → le t0 one ∧ t0 ≠ one →
      ∃ q : Nat → R,
        (∀ n, le t0 (q n) ∧ q n ≠ t0 ∧ le (q n) one) ∧
        @SeqTendsTo R instTop q t0
  /-- Every `t0 < 1` in `[0, 1]` has the property that if `S` is closed and intersects `[0, 1]`,
      it also has a maximum (symmetric to `closed_unit_has_min`, used for the right-side path). -/
  closed_unit_has_max :
    ∀ S : Set R, @IsClosed R instTop S →
      (∃ t, le zero t ∧ le t one ∧ S t) →
      ∃ t0, le zero t0 ∧ le t0 one ∧ S t0 ∧ ∀ t, le zero t → le t one → S t → le t t0

section WithRealModel

variable (RM : RealLineModel)

def StronglyConnectedSpace (X : Type u) [TopSpace X] : Prop :=
  ∀ f : X → RM.R, @Continuous X _ RM.R RM.instTop f → ∀ x y : X, f x = f y

def PseudocompactSpace (X : Type u) [TopSpace X] : Prop :=
  ∀ f : X → RM.R, @Continuous X _ RM.R RM.instTop f →
    (∃ M : RM.R, ∀ x : X, RM.le (f x) M) ∧ (∃ m : RM.R, ∀ x : X, RM.le m (f x))

theorem pseudocompact_of_stronglyConnected {X : Type u} [TopSpace X]
    (h : StronglyConnectedSpace RM X) : PseudocompactSpace RM X := by
  intro f hf
  by_cases hne : ∃ _x : X, True
  · rcases hne with ⟨x0, _⟩
    exact ⟨⟨f x0, fun x => h f hf x x0 ▸ RM.le_refl _⟩,
           ⟨f x0, fun x => h f hf x x0 ▸ RM.le_refl _⟩⟩
  · exact ⟨⟨RM.zero, fun x => False.elim (hne ⟨x, trivial⟩)⟩,
           ⟨RM.zero, fun x => False.elim (hne ⟨x, trivial⟩)⟩⟩

def UnitInterval : Set RM.R := fun t => RM.le RM.zero t ∧ RM.le t RM.one

/-- Continuous path inside a subset `V ⊆ X`. -/
def PathIn {X : Type u} [TopSpace X] (V : Set X) (x y : X) : Prop :=
  ∃ γ : RM.R → X,
    @Continuous RM.R RM.instTop X _ γ ∧ γ RM.zero = x ∧ γ RM.one = y ∧
    ∀ t, UnitInterval RM t → V (γ t)

/-- `LocallyArcConnectedSpace` implies `LocallyPathConnectedSpace` and `LocallyConnectedSpace`. -/
structure LocallyArcConnectedSpace (X : Type u) [TopSpace X] : Prop where
  locallyConnected : LocallyConnectedSpace X
  locallyPathConnected :
    ∀ (x : X) (U : Set X), IsOpen U → U x →
      ∃ V : Set X, IsOpen V ∧ V x ∧ Subset V U ∧ ∀ a b, V a → V b → PathIn RM V a b

end WithRealModel

/-! =========================================================================
    GROUP 1 (120 PTS): LocallyConnected ∧ ZeroDimensional → Partition Topology
    Disproves TBE-OP-7452 (60 pts, B/D3) & TBE-OP-7453 (60 pts, B/D3)
    ========================================================================= -/

section Group1

variable {X : Type u} [TopSpace X]

/-- Core Partition Lemma: in any locally connected, zero-dimensional space,
    every open set is closed (hence clopen). -/
theorem isClosed_of_isOpen_of_lc_zd
    (hlc : LocallyConnectedSpace X) (hzd : ZeroDimensionalSpace X)
    {U : Set X} (hU : IsOpen U) : IsClosed U := by
  change IsOpen (compl U)
  rw [isOpen_iff_forall_open_subset]
  intro x hnx
  rcases hlc x univ isOpen_univ trivial with ⟨V, hVo, hVx, _, hVconn⟩
  refine ⟨V, hVo, hVx, ?_⟩
  intro y hVy hUy
  rcases hzd.2 U hU y hUy with ⟨C, ⟨hCo, hCcl⟩, hCy, hCU⟩
  have hsub : Subset V (union C (compl C)) := fun z _ => Classical.em (C z)
  have hne1 : Nonempty (inter V C) := ⟨y, hVy, hCy⟩
  have hne2 : Nonempty (inter V (compl C)) := ⟨x, hVx, fun hxC => hnx (hCU x hxC)⟩
  rcases hVconn C (compl C) hCo hCcl hsub hne1 hne2 with ⟨z, _, hzC, hznC⟩
  exact hznC hzC

/-- Every locally connected, zero-dimensional space is extremally disconnected. -/
theorem extremallyDisconnected_of_lc_zd
    (hlc : LocallyConnectedSpace X) (hzd : ZeroDimensionalSpace X) :
    ExtremallyDisconnected X := by
  intro U hU
  have hcl : IsClosed U := isClosed_of_isOpen_of_lc_zd hlc hzd hU
  rw [isClosed_iff_closure_eq.mp hcl]
  exact hU

/-- Every locally connected, zero-dimensional space has a 1-locally finite (hence σ-locally finite) base. -/
theorem sigmaLocallyFiniteBase_of_lc_zd
    (hlc : LocallyConnectedSpace X) (hzd : ZeroDimensionalSpace X) :
    SigmaLocallyFiniteBase X := by
  have hcomp : ∀ x : X, ∃ V, IsOpen V ∧ V x ∧ IsPreconnected V := fun x => by
    rcases hlc x univ isOpen_univ trivial with ⟨V, hVo, hVx, _, hVc⟩
    exact ⟨V, hVo, hVx, hVc⟩
  let V : X → Set X := fun x => Classical.choose (hcomp x)
  have hVo : ∀ x, IsOpen (V x) := fun x => (Classical.choose_spec (hcomp x)).1
  have hVx : ∀ x, V x x := fun x => (Classical.choose_spec (hcomp x)).2.1
  have hVc : ∀ x, IsPreconnected (V x) := fun x => (Classical.choose_spec (hcomp x)).2.2
  have hmin : ∀ x U, IsOpen U → U x → Subset (V x) U := by
    intro x U hU hUx y hVy
    have hUcl : IsClosed U := isClosed_of_isOpen_of_lc_zd hlc hzd hU
    by_cases hUy : U y
    · exact hUy
    · have hsub : Subset (V x) (union U (compl U)) := fun z _ => Classical.em (U z)
      rcases hVc x U (compl U) hU hUcl hsub ⟨x, hVx x, hUx⟩ ⟨y, hVy, hUy⟩ with ⟨z, _, hz1, hz2⟩
      exact False.elim (hz2 hz1)
  have hsame : ∀ x y, Nonempty (inter (V x) (V y)) → V x = V y := by
    rintro x y ⟨z, hzx, hzy⟩
    apply set_ext; intro w
    constructor
    · intro hwx
      -- `V y` is clopen and intersects connected `V x` at `z`, so `V x ⊆ V y`
      by_cases hwy : V y w
      · exact hwy
      · have hVycl : IsClosed (V y) := isClosed_of_isOpen_of_lc_zd hlc hzd (hVo y)
        rcases hVc x (V y) (compl (V y)) (hVo y) hVycl
          (fun t _ => Classical.em (V y t)) ⟨z, hzx, hzy⟩ ⟨w, hwx, hwy⟩ with ⟨t, _, ht1, ht2⟩
        exact False.elim (ht2 ht1)
    · intro hwy
      by_cases hwx : V x w
      · exact hwx
      · have hVxcl : IsClosed (V x) := isClosed_of_isOpen_of_lc_zd hlc hzd (hVo x)
        rcases hVc y (V x) (compl (V x)) (hVo x) hVxcl
          (fun t _ => Classical.em (V x t)) ⟨z, hzy, hzx⟩ ⟨w, hwy, hwx⟩ with ⟨t, _, ht1, ht2⟩
        exact False.elim (ht2 ht1)
  let B0 : Set (Set X) := fun u => ∃ x, V x = u
  let F : Nat → Set (Set X) := fun n => if n = 0 then B0 else empty
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · rintro u ⟨n, hn⟩
    by_cases h0 : n = 0
    · subst h0; rcases hn with ⟨x, rfl⟩; exact hVo x
    · simp [F, h0, empty] at hn
  · intro U hU x hUx
    exact ⟨V x, ⟨0, ⟨x, rfl⟩⟩, hVx x, hmin x U hU hUx⟩
  · intro n x
    by_cases h0 : n = 0
    · subst h0
      refine ⟨V x, hVo x, hVx x, ?_⟩
      refine finite_subset (t := singleton (⟨V x, ⟨x, rfl⟩⟩ : {u // F 0 u}))
        (finite_singleton _) ?_
      rintro ⟨u, ⟨y, rfl⟩⟩ hne
      apply Subtype.ext
      exact hsame y x hne
    · refine ⟨univ, isOpen_univ, trivial, ?_⟩
      refine finite_subset (t := empty) finite_empty ?_
      rintro ⟨u, hu⟩ _
      simp [F, h0, empty] at hu

/-- Target TBE-OP-7452 (60 pts, Tier B/D3). -/
def Curated100Frontier7452 (RM : RealLineModel) : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    LocallyArcConnectedSpace RM X ∧ ZeroDimensionalSpace X ∧ ¬ SigmaLocallyFiniteBase X

/-- Target TBE-OP-7453 (60 pts, Tier B/D3). -/
def Curated100Frontier7453 (RM : RealLineModel) : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    LocallyArcConnectedSpace RM X ∧ ZeroDimensionalSpace X ∧ ¬ ExtremallyDisconnected X

theorem tbe_op_7452_disproved (RM : RealLineModel) : ¬ Curated100Frontier7452 RM := by
  rintro ⟨X, _, hlac, hzd, hnslf⟩
  exact hnslf (sigmaLocallyFiniteBase_of_lc_zd hlac.locallyConnected hzd)

theorem tbe_op_7453_disproved (RM : RealLineModel) : ¬ Curated100Frontier7453 RM := by
  rintro ⟨X, _, hlac, hzd, hned⟩
  exact hned (extremallyDisconnected_of_lc_zd hlac.locallyConnected hzd)

end Group1

/-! =========================================================================
    GROUP 2 (70 PTS): Ultraconnected ∧ SigmaLocallyFiniteBase → SecondCountable
    Disproves TBE-OP-7094 (60 pts, B/D3) & TBE-OP-8516 (10 pts, C/D2)
    ========================================================================= -/

section Group2

variable {X : Type u} [TopSpace X]

/-- In any space with a σ-locally finite base, only countably many basis elements
    contain a given point `x0`. -/
theorem countable_basis_at_point
    (B : Nat → Set (Set X))
    (hLf : ∀ n, LocallyFinite (fun b : {u // B n u} => b.val))
    (x0 : X) :
    Countable' (fun u : Set X => iUnion B u ∧ u x0) := by
  let L : Nat → Set (Set X) := fun n u => B n u ∧ u x0
  have hsub : Subset (fun u => iUnion B u ∧ u x0) (iUnion L) := by
    rintro u ⟨⟨n, hnu⟩, hx0⟩; exact ⟨n, hnu, hx0⟩
  apply countable'_subset _ hsub
  apply countable'_iUnion_nat
  intro n
  rcases hLf n x0 with ⟨W, _, hWx0, hfin⟩
  have hfinL : Finite (fun b : {u // B n u} => b.val x0) :=
    finite_subset hfin (fun b hb => ⟨x0, hb, hWx0⟩)
  rcases hfinL with ⟨k, f, hf⟩
  have hfin_u : Finite (L n) :=
    ⟨k, fun i => (f i).val, fun u ⟨hnu, hux0⟩ => by
      rcases hf ⟨u, hnu⟩ hux0 with ⟨i, hi⟩
      exact ⟨i, congrArg Subtype.val hi⟩⟩
  exact finite_implies_countable' hfin_u

/-- Core Theorem: Every ultraconnected space with a σ-locally finite base is second countable. -/
theorem secondCountable_of_ultraconnected_of_sigmaLocallyFiniteBase
    (hslf : SigmaLocallyFiniteBase X) (huc : UltraconnectedSpace X) :
    SecondCountableTopology X := by
  rcases hslf with ⟨B, hB, hLf⟩
  -- Restrict to nonempty basis elements: `B' n u := B n u ∧ Nonempty u`
  let B' : Nat → Set (Set X) := fun n u => B n u ∧ Nonempty u
  have hB'_basis : IsTopologicalBasis (iUnion B') := by
    refine ⟨fun u ⟨n, hnu, _⟩ => hB.1 u ⟨n, hnu⟩, fun U hU x hUx => ?_⟩
    rcases hB.2 U hU x hUx with ⟨b, ⟨n, hnb⟩, hbx, hbU⟩
    exact ⟨b, ⟨n, hnb, ⟨x, hbx⟩⟩, hbx, hbU⟩
  refine ⟨iUnion B', hB'_basis, ?_⟩
  apply countable'_iUnion_nat
  intro n
  by_cases hne : ∃ u, B' n u
  · rcases hne with ⟨u0, _, ⟨x0, hx0⟩⟩
    let C : Set (Set X) := fun c => iUnion B c ∧ c x0
    have hC : Countable' C := countable_basis_at_point B hLf x0
    -- For each `u ∈ B' n`, pick `c_u ∈ C` meeting `u` and meeting only finitely many `v ∈ B n`
    have hpick : ∀ u : {u // B' n u},
        ∃ c : {c // C c}, Nonempty (inter u.val c.val) ∧
          Finite (fun v : {v // B n v} => Nonempty (inter v.val c.val)) := by
      rintro ⟨u, ⟨hnu, ⟨xu, hxu⟩⟩⟩
      rcases huc x0 xu with ⟨z, hz0, hzu⟩
      rcases hLf n z with ⟨W, hWo, hWz, hWfin⟩
      rcases hB.2 W hWo z hWz with ⟨c, hcB, hcz, hcW⟩
      have hco : IsOpen c := hB.1 c hcB
      have hcx0 : c x0 := by
        rcases hz0 c hco hcz with ⟨w, hcw, hw⟩
        exact hw ▸ hcw
      have hcxu : c xu := by
        rcases hzu c hco hcz with ⟨w, hcw, hw⟩
        exact hw ▸ hcw
      refine ⟨⟨c, ⟨hcB, hcx0⟩⟩, ⟨xu, hxu, hcxu⟩, ?_⟩
      exact finite_subset hWfin (fun v ⟨w, hwv, hwc⟩ => ⟨w, hwv, hcW w hwc⟩)
    let φ : {u // B' n u} → {c // C c} := fun u => Classical.choose (hpick u)
    have hφ_meet : ∀ u, Nonempty (inter u.val (φ u).val) := fun u => (Classical.choose_spec (hpick u)).1
    have hφ_fin : ∀ u, Finite (fun v : {v // B n v} => Nonempty (inter v.val (φ u).val)) :=
      fun u => (Classical.choose_spec (hpick u)).2
    refine countable'_of_countable_fibers hC φ ?_
    intro c
    -- Show the fiber `{u // φ u = c}` is finite (hence countable)
    by_cases hfib_ne : ∃ u : {u // B' n u}, φ u = c
    · rcases hfib_ne with ⟨u1, hu1⟩
      have hfin_c : Finite (fun v : {v // B n v} => Nonempty (inter v.val c.val)) := by
        rw [← hu1]; exact hφ_fin u1
      rcases hfin_c with ⟨k, g, hg⟩
      have hfin_fib : Finite (fun u : {u // B' n u} => φ u = c) := by
        -- Build map Fin k → {u // B' n u} by picking `u` matching `g i` when possible
        refine ⟨k, fun i =>
          if h : ∃ u : {u // B' n u}, u.val = (g i).val then Classical.choose h else u1, ?_⟩
        intro u hu
        have hmeet : Nonempty (inter u.val c.val) := hu ▸ hφ_meet u
        rcases hg ⟨u.val, u.property.1⟩ hmeet with ⟨i, hi⟩
        refine ⟨i, ?_⟩
        have hex : ∃ u' : {u' // B' n u'}, u'.val = (g i).val :=
          ⟨u, (congrArg (fun z : {v // B n v} => z.val) hi).symm⟩
        simp only [hex, ↓reduceDIte]
        apply Subtype.ext
        rw [Classical.choose_spec hex]
        exact congrArg (fun z : {v // B n v} => z.val) hi
      exact finite_implies_countable' hfin_fib
    · exact finite_implies_countable' (finite_subset finite_empty (fun u hu => hfib_ne ⟨u, hu⟩))
  · exact finite_implies_countable' (finite_subset finite_empty (fun u hu => hne ⟨u, hu⟩))

theorem ccc_of_secondCountable (h2 : SecondCountableTopology X) : CCC X := by
  rcases h2 with ⟨B, hB, hBc⟩
  intro S hS hdisj
  have hpick : ∀ u : {u // S u}, ∃ b : {b // B b}, Nonempty b.val ∧ Subset b.val u.val := by
    rintro ⟨u, hu⟩
    rcases (hS u hu).2 with ⟨x, hx⟩
    rcases hB.2 u (hS u hu).1 x hx with ⟨b, hbB, hbx, hbu⟩
    exact ⟨⟨b, hbB⟩, ⟨x, hbx⟩, hbu⟩
  let φ : {u // S u} → {b // B b} := fun u => Classical.choose (hpick u)
  have hφ_ne : ∀ u, Nonempty (φ u).val := fun u => (Classical.choose_spec (hpick u)).1
  have hφ_sub : ∀ u, Subset (φ u).val u.val := fun u => (Classical.choose_spec (hpick u)).2
  have hinj : Function.Injective φ := by
    intro u1 u2 heq
    apply Subtype.ext
    apply Classical.byContradiction
    intro hne
    rcases hφ_ne u1 with ⟨x, hx⟩
    have hx1 : u1.val x := hφ_sub u1 x hx
    have hx2 : u2.val x := hφ_sub u2 x (heq ▸ hx)
    exact hdisj u1.val u2.val u1.property u2.property hne x ⟨hx1, hx2⟩
  rcases hBc with ⟨g, hg⟩
  exact ⟨fun u => g (φ u), fun u1 u2 h => hinj (hg h)⟩

theorem weightAtMostContinuum_of_secondCountable (h2 : SecondCountableTopology X) :
    WeightAtMostContinuum X := by
  rcases h2 with ⟨B, hB, hBc⟩
  exact ⟨B, hB, card_le_continuum_of_countable' hBc⟩

/-- Target TBE-OP-7094 (60 pts, Tier B/D3). -/
def Curated100Frontier7094 : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    SigmaLocallyFiniteBase X ∧ UltraconnectedSpace X ∧ ¬ CCC X

/-- Target TBE-OP-8516 (10 pts, Tier C/D2). -/
def Curated100Frontier8516 : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    SigmaLocallyFiniteBase X ∧ UltraconnectedSpace X ∧ ¬ WeightAtMostContinuum X

theorem tbe_op_7094_disproved : ¬ Curated100Frontier7094 := by
  rintro ⟨X, _, hslf, huc, hnccc⟩
  exact hnccc (ccc_of_secondCountable (secondCountable_of_ultraconnected_of_sigmaLocallyFiniteBase hslf huc))

theorem tbe_op_8516_disproved : ¬ Curated100Frontier8516 := by
  rintro ⟨X, _, hslf, huc, hnw⟩
  exact hnw (weightAtMostContinuum_of_secondCountable
    (secondCountable_of_ultraconnected_of_sigmaLocallyFiniteBase hslf huc))

end Group2

/-! =========================================================================
    GROUP 3 (140 PTS): Generalized Khalimsky Hedgehog `Option ((Continuum → Bool) × Nat)`
    Proves TBE-OP-7005 (60 pts, B/D3), TBE-OP-7095 (60 pts, B/D3),
           TBE-OP-8749 (10 pts, C/D2), TBE-OP-9338 (10 pts, C/D2)
    ========================================================================= -/

section Group3

abbrev SpineIdx : Type := Continuum → Bool
abbrev Hedgehog : Type := Option (SpineIdx × Nat)

/-- Basic open neighborhood of a spine point `(α, n)` in the Khalimsky topology on `ℕ`:
    even `2k` is isolated `{2k}`; odd `2k+1` has 3-point nbhd `{2k, 2k+1, 2k+2}`. -/
def spineNbhd (α : SpineIdx) (n : Nat) : Set Hedgehog :=
  fun x => match x with
  | none => False
  | some (β, j) => β = α ∧ (if n % 2 = 0 then j = n else j = n - 1 ∨ j = n ∨ j = n + 1)

/-- Basic open neighborhood `W m` of the apex `none`: apex plus all spine points with index `≥ 2*m`. -/
def apexNbhd (m : Nat) : Set Hedgehog :=
  fun x => match x with
  | none => True
  | some (_, j) => 2 * m ≤ j

/-- Explicit topology on `Hedgehog`: `U` is open iff every point of `U` has a basic nbhd inside `U`. -/
def hedgehogIsOpen (U : Set Hedgehog) : Prop :=
  (U none → ∃ m, Subset (apexNbhd m) U) ∧
  (∀ α n, U (some (α, n)) → Subset (spineNbhd α n) U)

theorem mem_spineNbhd_self (α : SpineIdx) (n : Nat) : spineNbhd α n (some (α, n)) := by
  dsimp [spineNbhd]
  refine ⟨rfl, ?_⟩
  by_cases h : n % 2 = 0 <;> simp [h]

theorem spineNbhd_subset_spineNbhd {α : SpineIdx} {n : Nat} {β : SpineIdx} {j : Nat}
    (h : spineNbhd α n (some (β, j))) : Subset (spineNbhd β j) (spineNbhd α n) := by
  dsimp [spineNbhd] at h
  rcases h with ⟨rfl, hjn⟩
  intro x hx
  cases x with
  | none => exact hx
  | some p =>
    rcases p with ⟨γ, k⟩
    dsimp [spineNbhd] at hx ⊢
    rcases hx with ⟨rfl, hkj⟩
    refine ⟨rfl, ?_⟩
    by_cases hn : n % 2 = 0
    · simp [hn] at hjn
      subst hjn
      simp [hn] at hkj ⊢
      exact hkj
    · simp [hn] at hjn ⊢
      rcases hjn with rfl | rfl | rfl
      · have hev : (n - 1) % 2 = 0 := by omega
        simp [hev] at hkj; exact Or.inl hkj
      · simp [hn] at hkj; exact hkj
      · have hev : (n + 1) % 2 = 0 := by omega
        simp [hev] at hkj; exact Or.inr (Or.inr hkj)

theorem spineNbhd_subset_apexNbhd {m : Nat} {α : SpineIdx} {n : Nat}
    (h : apexNbhd m (some (α, n))) : Subset (spineNbhd α n) (apexNbhd m) := by
  dsimp [apexNbhd] at h
  intro x hx
  cases x with
  | none => exact False.elim hx
  | some p =>
    rcases p with ⟨β, j⟩
    dsimp [spineNbhd, apexNbhd] at hx ⊢
    rcases hx with ⟨_, hjn⟩
    by_cases hn : n % 2 = 0
    · simp [hn] at hjn; omega
    · simp [hn] at hjn; omega

instance hedgehogTopSpace : TopSpace Hedgehog where
  IsOpen := hedgehogIsOpen
  isOpen_univ := ⟨fun _ => ⟨0, fun _ _ => trivial⟩, fun _ _ _ _ _ => trivial⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun hnone => ?_, fun α n hsp => ?_⟩
    · rcases hU.1 hnone.1 with ⟨m1, hm1⟩
      rcases hV.1 hnone.2 with ⟨m2, hm2⟩
      refine ⟨max m1 m2, fun x hx => ?_⟩
      cases x with
      | none => exact ⟨hm1 none trivial, hm2 none trivial⟩
      | some p =>
        dsimp [apexNbhd] at hx
        exact ⟨hm1 (some p) (by dsimp [apexNbhd]; omega),
               hm2 (some p) (by dsimp [apexNbhd]; omega)⟩
    · exact fun x hx => ⟨hU.2 α n hsp.1 x hx, hV.2 α n hsp.2 x hx⟩
  isOpen_sUnion S hS := by
    refine ⟨fun ⟨U, hUS, hUnone⟩ => ?_, fun α n ⟨U, hUS, hUsp⟩ => ?_⟩
    · rcases (hS U hUS).1 hUnone with ⟨m, hm⟩
      exact ⟨m, fun x hx => ⟨U, hUS, hm x hx⟩⟩
    · exact fun x hx => ⟨U, hUS, (hS U hUS).2 α n hUsp x hx⟩

theorem isOpen_apexNbhd (m : Nat) : IsOpen (apexNbhd m) :=
  ⟨fun _ => ⟨m, fun _ h => h⟩, fun _ _ h => spineNbhd_subset_apexNbhd h⟩

theorem isOpen_spineNbhd (α : SpineIdx) (n : Nat) : IsOpen (spineNbhd α n) :=
  ⟨fun h => False.elim h, fun _ _ h => spineNbhd_subset_spineNbhd h⟩

/-- `Hedgehog` has a σ-locally finite base! -/
theorem hedgehog_sigmaLocallyFiniteBase : SigmaLocallyFiniteBase Hedgehog := by
  let B : Nat → Set (Set Hedgehog) := fun k =>
    if k % 2 = 0 then singleton (apexNbhd (k / 2))
    else fun u => ∃ α : SpineIdx, spineNbhd α (k / 2) = u
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · rintro u ⟨k, hk⟩
    by_cases hpar : k % 2 = 0
    · simp [B, hpar, singleton] at hk; subst hk; exact isOpen_apexNbhd (k / 2)
    · simp [B, hpar] at hk; rcases hk with ⟨α, rfl⟩; exact isOpen_spineNbhd α (k / 2)
  · intro U hU x hUx
    cases x with
    | none =>
      rcases hU.1 hUx with ⟨m, hm⟩
      refine ⟨apexNbhd m, ⟨2 * m, ?_⟩, trivial, hm⟩
      have hpar : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simp [B, hpar, hdiv, singleton]
    | some p =>
      rcases p with ⟨α, n⟩
      refine ⟨spineNbhd α n, ⟨2 * n + 1, ?_⟩, mem_spineNbhd_self α n, hU.2 α n hUx⟩
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp [B, hdiv]
  · intro k x
    by_cases hpar : k % 2 = 0
    · refine ⟨univ, isOpen_univ, trivial, ?_⟩
      refine ⟨1, fun _ => ⟨apexNbhd (k / 2), by simp [B, hpar, singleton]⟩, ?_⟩
      rintro ⟨u, hu⟩ _
      simp [B, hpar, singleton] at hu
      exact ⟨⟨0, Nat.zero_lt_one⟩, Subtype.ext hu.symm⟩
    · cases x with
      | none =>
        -- `apexNbhd (k / 2 + 1)` is DISJOINT from EVERY `spineNbhd α (k / 2)`!
        refine ⟨apexNbhd (k / 2 + 1), isOpen_apexNbhd _, trivial, ?_⟩
        refine finite_subset finite_empty ?_
        rintro ⟨u, hu⟩ ⟨z, hzu, hza⟩
        simp [B, hpar] at hu
        rcases hu with ⟨α, rfl⟩
        cases z with
        | none => exact False.elim hzu
        | some p =>
          rcases p with ⟨β, j⟩
          dsimp [spineNbhd, apexNbhd] at hzu hza
          by_cases hev : (k / 2) % 2 = 0
          · simp [hev] at hzu; omega
          · simp [hev] at hzu; omega
      | some p =>
        rcases p with ⟨β, j⟩
        -- `spineNbhd β j` only intersects spine `β`, so at most ONE set `spineNbhd β (k / 2)`!
        refine ⟨spineNbhd β j, isOpen_spineNbhd β j, mem_spineNbhd_self β j, ?_⟩
        refine ⟨1, fun _ => ⟨spineNbhd β (k / 2), by simp [B, hpar]⟩, ?_⟩
        rintro ⟨u, hu⟩ ⟨z, hzu, hzb⟩
        simp [B, hpar] at hu
        rcases hu with ⟨α, rfl⟩
        cases z with
        | none => exact False.elim hzu
        | some q =>
          rcases q with ⟨γ, l⟩
          dsimp [spineNbhd] at hzu hzb
          have hαβ : α = β := hzu.1.symm.trans hzb.1
          subst hαβ
          exact ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩

/-- Every continuous map from `Hedgehog` into a Hausdorff space is CONSTANT! -/
theorem hedgehog_const_to_t2 {Y : Type v} [TopSpace Y] (hT2 : T2Space Y)
    (f : Hedgehog → Y) (hf : Continuous f) (x y : Hedgehog) : f x = f y := by
  -- Step 1: On each spine `α`, `f (some (α, n)) = f (some (α, 0))` for all `n`.
  have hstep_even : ∀ α k, f (some (α, 2 * k)) = f (some (α, 2 * k + 1)) := by
    intro α k
    apply Classical.byContradiction
    intro hne
    rcases hT2 _ _ hne with ⟨U, V, hUo, hVo, hU, hV, hdisj⟩
    have hpreV : IsOpen (preimage f V) := hf V hVo
    have hsub := hpreV.2 α (2 * k + 1) hV
    have hmem : spineNbhd α (2 * k + 1) (some (α, 2 * k)) := by
      dsimp [spineNbhd]
      simp
    exact hdisj _ ⟨hU, hsub _ hmem⟩
  have hstep_odd : ∀ α k, f (some (α, 2 * k + 1)) = f (some (α, 2 * k + 2)) := by
    intro α k
    apply Classical.byContradiction
    intro hne
    rcases hT2 _ _ hne with ⟨U, V, hUo, hVo, hU, hV, hdisj⟩
    have hpreU : IsOpen (preimage f U) := hf U hUo
    have hsub := hpreU.2 α (2 * k + 1) hU
    have hmem : spineNbhd α (2 * k + 1) (some (α, 2 * k + 2)) := by
      dsimp [spineNbhd]
      simp
    exact hdisj _ ⟨hsub _ hmem, hV⟩
  have hspine : ∀ α n, f (some (α, n)) = f (some (α, 0)) := by
    intro α n
    induction n with
    | zero => rfl
    | succ m ih =>
      by_cases hm : m % 2 = 0
      · have h2 : m = 2 * (m / 2) := by omega
        have heq := hstep_even α (m / 2)
        have h1 : 2 * (m / 2) + 1 = m + 1 := by omega
        rw [h1, ← h2] at heq
        exact heq.symm.trans ih
      · have h2 : m = 2 * (m / 2) + 1 := by omega
        have heq := hstep_odd α (m / 2)
        have h1 : 2 * (m / 2) + 2 = m + 1 := by omega
        rw [h1, ← h2] at heq
        exact heq.symm.trans ih
  -- Step 2: Every spine equals `f none`.
  have hapex : ∀ α, f (some (α, 0)) = f none := by
    intro α
    apply Classical.byContradiction
    intro hne
    rcases hT2 _ _ hne with ⟨U, V, hUo, hVo, hU, hV, hdisj⟩
    have hpreV : IsOpen (preimage f V) := hf V hVo
    rcases hpreV.1 hV with ⟨m, hm⟩
    have hmem : apexNbhd m (some (α, 2 * m)) := by dsimp [apexNbhd]; exact Nat.le_refl _
    have hV2m : V (f (some (α, 2 * m))) := hm _ hmem
    rw [hspine α (2 * m)] at hV2m
    exact hdisj _ ⟨hU, hV2m⟩
  -- Step 3: All points have the same image as `none`.
  have hall : ∀ z : Hedgehog, f z = f none := by
    intro z
    cases z with
    | none => rfl
    | some p => exact (hspine p.1 p.2).trans (hapex p.1)
  exact (hall x).trans (hall y).symm

theorem hedgehog_stronglyConnected (RM : RealLineModel) :
    StronglyConnectedSpace RM Hedgehog := by
  letI : TopSpace RM.R := RM.instTop
  intro f hf x y
  exact hedgehog_const_to_t2 RM.t2 f hf x y

theorem hedgehog_pseudocompact (RM : RealLineModel) :
    PseudocompactSpace RM Hedgehog :=
  pseudocompact_of_stronglyConnected RM (hedgehog_stronglyConnected RM)

/-- The isolated points `{(α, 0) | α : SpineIdx}` are pairwise disjoint open singletons. -/
theorem isOpen_isolated_zero (α : SpineIdx) : IsOpen (singleton (some (α, 0) : Hedgehog)) := by
  have heq : singleton (some (α, 0) : Hedgehog) = spineNbhd α 0 := by
    apply set_ext; intro x
    cases x with
    | none => simp [singleton, spineNbhd]
    | some p =>
      rcases p with ⟨β, j⟩
      simp [singleton, spineNbhd]
  rw [heq]
  exact isOpen_spineNbhd α 0

theorem hedgehog_not_weightAtMostContinuum : ¬ WeightAtMostContinuum Hedgehog := by
  rintro ⟨B, hB, ⟨g, hg⟩⟩
  -- For each `α : SpineIdx`, `{some (α, 0)}` is open, so some `b_α ∈ B` equals `{some (α, 0)}`!
  have hpick : ∀ α : SpineIdx, ∃ b : {b // B b}, b.val = singleton (some (α, 0)) := by
    intro α
    rcases hB.2 _ (isOpen_isolated_zero α) (some (α, 0)) rfl with ⟨b, hbB, hb0, hbsub⟩
    refine ⟨⟨b, hbB⟩, set_ext fun x => ⟨hbsub x, fun hx => hx ▸ hb0⟩⟩
  let φ : SpineIdx → {b // B b} := fun α => Classical.choose (hpick α)
  have hφ : ∀ α, (φ α).val = singleton (some (α, 0)) := fun α => Classical.choose_spec (hpick α)
  have hinj : Function.Injective (fun α => (g (φ α)).val) := by
    intro α1 α2 h
    have heq : φ α1 = φ α2 := hg (Subtype.ext h)
    have hset : singleton (some (α1, 0) : Hedgehog) = singleton (some (α2, 0)) := by
      rw [← hφ α1, ← hφ α2, heq]
    have hmem : (singleton (some (α2, 0) : Hedgehog)) (some (α1, 0)) := by
      rw [← hset]; rfl
    injection hmem with hp
    exact congrArg Prod.fst hp
  exact cantor_no_inj_powerset Continuum ⟨fun α => (g (φ α)).val, hinj⟩

theorem hedgehog_not_secondCountable : ¬ SecondCountableTopology Hedgehog :=
  fun h2 => hedgehog_not_weightAtMostContinuum (weightAtMostContinuum_of_secondCountable h2)

theorem hedgehog_not_ccc : ¬ CCC Hedgehog := by
  intro hccc
  let S : Set (Set Hedgehog) := fun u => ∃ α : SpineIdx, singleton (some (α, 0)) = u
  have hSc : Countable' S := by
    apply hccc S
    · rintro u ⟨α, rfl⟩
      exact ⟨isOpen_isolated_zero α, ⟨some (α, 0), rfl⟩⟩
    · rintro u1 u2 ⟨α1, rfl⟩ ⟨α2, rfl⟩ hne x ⟨h1, h2⟩
      apply hne
      rw [← h1, ← h2]
  rcases hSc with ⟨f, hf⟩
  have hCard : CardLe S (univ : Set Continuum) := card_le_continuum_of_countable' ⟨f, hf⟩
  rcases hCard with ⟨g, hg⟩
  have hinj : Function.Injective (fun α : SpineIdx => (g ⟨singleton (some (α, 0)), ⟨α, rfl⟩⟩).val) := by
    intro α1 α2 h
    have heq : (⟨singleton (some (α1, 0)), ⟨α1, rfl⟩⟩ : {u // S u}) =
               ⟨singleton (some (α2, 0)), ⟨α2, rfl⟩⟩ := hg (Subtype.ext h)
    have hset : singleton (some (α1, 0) : Hedgehog) = singleton (some (α2, 0)) :=
      congrArg Subtype.val heq
    have hmem : (singleton (some (α2, 0) : Hedgehog)) (some (α1, 0)) := by
      rw [← hset]; rfl
    injection hmem with hp
    exact congrArg Prod.fst hp
  exact cantor_no_inj_powerset Continuum ⟨_, hinj⟩

/-- Target TBE-OP-7005 (60 pts, Tier B/D3). -/
def Curated100Frontier7005 (RM : RealLineModel) : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    PseudocompactSpace RM X ∧ SigmaLocallyFiniteBase X ∧ ¬ SecondCountableTopology X

/-- Target TBE-OP-7095 (60 pts, Tier B/D3). -/
def Curated100Frontier7095 (RM : RealLineModel) : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    SigmaLocallyFiniteBase X ∧ StronglyConnectedSpace RM X ∧ ¬ CCC X

/-- Target TBE-OP-8749 (10 pts, Tier C/D2). -/
def Curated100Frontier8749 (RM : RealLineModel) : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    SigmaLocallyFiniteBase X ∧ StronglyConnectedSpace RM X ∧ ¬ WeightAtMostContinuum X

/-- Target TBE-OP-9338 (10 pts, Tier C/D2). -/
def Curated100Frontier9338 (RM : RealLineModel) : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    PseudocompactSpace RM X ∧ SigmaLocallyFiniteBase X ∧ ¬ WeightAtMostContinuum X

theorem tbe_op_7005_proved (RM : RealLineModel) : Curated100Frontier7005 RM :=
  ⟨Hedgehog, hedgehogTopSpace, hedgehog_pseudocompact RM,
   hedgehog_sigmaLocallyFiniteBase, hedgehog_not_secondCountable⟩

theorem tbe_op_7095_proved (RM : RealLineModel) : Curated100Frontier7095 RM :=
  ⟨Hedgehog, hedgehogTopSpace, hedgehog_sigmaLocallyFiniteBase,
   hedgehog_stronglyConnected RM, hedgehog_not_ccc⟩

theorem tbe_op_8749_proved (RM : RealLineModel) : Curated100Frontier8749 RM :=
  ⟨Hedgehog, hedgehogTopSpace, hedgehog_sigmaLocallyFiniteBase,
   hedgehog_stronglyConnected RM, hedgehog_not_weightAtMostContinuum⟩

theorem tbe_op_9338_proved (RM : RealLineModel) : Curated100Frontier9338 RM :=
  ⟨Hedgehog, hedgehogTopSpace, hedgehog_pseudocompact RM,
   hedgehog_sigmaLocallyFiniteBase, hedgehog_not_weightAtMostContinuum⟩

end Group3

/-! =========================================================================
    GROUP 4 (110 PTS): Linearly Orderable (LOTS) + LocallyConnected / LocallyPathConnected
    Disproves TBE-OP-6998 (30 pts, B/D2), TBE-OP-7361 (30 pts, B/D2),
              TBE-OP-7203 (30 pts, B/D2), TBE-OP-8033 (10 pts, C/D2),
              TBE-OP-8447 (10 pts, C/D2)
    ========================================================================= -/

section Group4

structure LinOrder (X : Type u) where
  le : X → X → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_antisymm : ∀ x y, le x y → le y x → x = y
  le_total : ∀ x y, le x y ∨ le y x

namespace LinOrder
variable {X : Type u} (o : LinOrder X)

def lt (x y : X) : Prop := o.le x y ∧ x ≠ y

theorem lt_of_lt_of_le {a b c : X} (h1 : o.lt a b) (h2 : o.le b c) : o.lt a c :=
  ⟨o.le_trans a b c h1.1 h2, fun heq => h1.2 (o.le_antisymm a b h1.1 (heq ▸ h2))⟩

theorem lt_of_le_of_lt {a b c : X} (h1 : o.le a b) (h2 : o.lt b c) : o.lt a c :=
  ⟨o.le_trans a b c h1 h2.1, fun heq => h2.2 (o.le_antisymm b c h2.1 (heq ▸ h1))⟩

theorem lt_trans {a b c : X} (h1 : o.lt a b) (h2 : o.lt b c) : o.lt a c :=
  o.lt_of_lt_of_le h1 h2.1

theorem not_lt_of_le {a b : X} (h : o.le b a) : ¬ o.lt a b :=
  fun hlt => hlt.2 (o.le_antisymm a b hlt.1 h)

theorem lt_or_le (a b : X) : o.lt a b ∨ o.le b a := by
  rcases o.le_total a b with h | h
  · by_cases heq : a = b
    · exact Or.inr (heq ▸ o.le_refl a)
    · exact Or.inl ⟨h, heq⟩
  · exact Or.inr h

theorem trichotomy (a b : X) : o.lt a b ∨ a = b ∨ o.lt b a := by
  rcases o.le_total a b with h | h
  · by_cases heq : a = b
    · exact Or.inr (Or.inl heq)
    · exact Or.inl ⟨h, heq⟩
  · by_cases heq : b = a
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr ⟨h, heq⟩)

def Ioi (a : X) : Set X := fun x => o.lt a x
def Iio (b : X) : Set X := fun x => o.lt x b
def Ioo (a b : X) : Set X := fun x => o.lt a x ∧ o.lt x b
def Icc (a b : X) : Set X := fun x => o.le a x ∧ o.le x b
def Ioc (a b : X) : Set X := fun x => o.lt a x ∧ o.le x b
def Ico (a b : X) : Set X := fun x => o.le a x ∧ o.lt x b
def Ici (a : X) : Set X := fun x => o.le a x
def Iic (b : X) : Set X := fun x => o.le x b

end LinOrder

/-- The order topology generated by open rays `Ioi a` and `Iio b`, characterized by
    its standard neighborhood basis: open rays `Ioi a`, `Iio b`, open intervals `Ioo a b`, and `univ`. -/
structure OrderTop (X : Type u) [TopSpace X] (o : LinOrder X) : Prop where
  isOpen_Ioi : ∀ a, IsOpen (o.Ioi a)
  isOpen_Iio : ∀ b, IsOpen (o.Iio b)
  nhds_basis : ∀ U x, IsOpen U → U x →
    (Subset univ U) ∨
    (∃ a, o.lt a x ∧ Subset (o.Ioi a) U) ∨
    (∃ b, o.lt x b ∧ Subset (o.Iio b) U) ∨
    (∃ a b, o.lt a x ∧ o.lt x b ∧ Subset (o.Ioo a b) U)

section OrderTopologyProofs

variable {X : Type u} [TopSpace X] {o : LinOrder X}

theorem orderTop_isOpen_Ioo (ho : OrderTop X o) (a b : X) : IsOpen (o.Ioo a b) :=
  isOpen_inter (ho.isOpen_Ioi a) (ho.isOpen_Iio b)

theorem orderTop_isClosed_Ici (ho : OrderTop X o) (a : X) : IsClosed (o.Ici a) := by
  have heq : compl (o.Ici a) = o.Iio a :=
    set_ext fun x => ⟨fun h => (o.lt_or_le x a).resolve_right h, fun h hle => o.not_lt_of_le hle h⟩
  change IsOpen (compl (o.Ici a))
  rw [heq]; exact ho.isOpen_Iio a

theorem orderTop_isClosed_Iic (ho : OrderTop X o) (b : X) : IsClosed (o.Iic b) := by
  have heq : compl (o.Iic b) = o.Ioi b :=
    set_ext fun x => ⟨fun h => (o.lt_or_le b x).resolve_right h, fun h hle => o.not_lt_of_le hle h⟩
  change IsOpen (compl (o.Iic b))
  rw [heq]; exact ho.isOpen_Ioi b

theorem orderTop_isClosed_Icc (ho : OrderTop X o) (a b : X) : IsClosed (o.Icc a b) := by
  have heq : compl (o.Icc a b) = union (o.Iio a) (o.Ioi b) := by
    apply set_ext; intro x
    constructor
    · intro h
      rcases o.lt_or_le x a with h1 | h1
      · exact Or.inl h1
      · rcases o.lt_or_le b x with h2 | h2
        · exact Or.inr h2
        · exact False.elim (h ⟨h1, h2⟩)
    · rintro (h1 | h2) ⟨ha, hb⟩
      · exact o.not_lt_of_le ha h1
      · exact o.not_lt_of_le hb h2
  change IsOpen (compl (o.Icc a b))
  rw [heq]; exact isOpen_union (ho.isOpen_Iio a) (ho.isOpen_Ioi b)

theorem orderTop_t2 (ho : OrderTop X o) : T2Space X := by
  intro x y hne
  have hsep : ∀ u v, o.lt u v →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ U u ∧ V v ∧ Disjoint U V := by
    intro u v huv
    by_cases hmid : ∃ m, o.lt u m ∧ o.lt m v
    · rcases hmid with ⟨m, hum, hmv⟩
      refine ⟨o.Iio m, o.Ioi m, ho.isOpen_Iio m, ho.isOpen_Ioi m, hum, hmv, ?_⟩
      rintro z ⟨hz1, hz2⟩
      exact o.not_lt_of_le hz2.1 hz1
    · refine ⟨o.Iio v, o.Ioi u, ho.isOpen_Iio v, ho.isOpen_Ioi u, huv, huv, ?_⟩
      rintro z ⟨hzv, huz⟩
      exact hmid ⟨z, huz, hzv⟩
  rcases o.trichotomy x y with hlt | rfl | hgt
  · exact hsep x y hlt
  · exact False.elim (hne rfl)
  · rcases hsep y x hgt with ⟨U, V, hUo, hVo, hUy, hVx, hdisj⟩
    exact ⟨V, U, hVo, hUo, hVx, hUy, fun z ⟨h1, h2⟩ => hdisj z ⟨h2, h1⟩⟩

/-- In a LOTS, every preconnected set is order-convex. -/
theorem ordConnected_of_isPreconnected (ho : OrderTop X o) {V : Set X} (hVc : IsPreconnected V)
    {a b x : X} (ha : V a) (hb : V b) (hax : o.le a x) (hxb : o.le x b) : V x := by
  by_cases hVx : V x
  · exact hVx
  · exfalso
    have hlt1 : o.lt a x := ⟨hax, fun heq => hVx (heq ▸ ha)⟩
    have hlt2 : o.lt x b := ⟨hxb, fun heq => hVx (heq.symm ▸ hb)⟩
    have hsub : Subset V (union (o.Iio x) (o.Ioi x)) := by
      intro z hz
      rcases o.trichotomy z x with h1 | rfl | h2
      · exact Or.inl h1
      · exact False.elim (hVx hz)
      · exact Or.inr h2
    rcases hVc (o.Iio x) (o.Ioi x) (ho.isOpen_Iio x) (ho.isOpen_Ioi x) hsub
      ⟨a, ha, hlt1⟩ ⟨b, hb, hlt2⟩ with ⟨z, _, hz1, hz2⟩
    exact o.not_lt_of_le hz2.1 hz1

/-- In a LOTS, if `Icc c d ⊆ V` with `V` preconnected, then every nonempty subset `S ⊆ Icc c d`
    has a least upper bound in `Icc c d`. -/
theorem lub_in_Icc_of_preconnected (ho : OrderTop X o) {V : Set X} (hVc : IsPreconnected V)
    {c d : X} (hcd : o.le c d) (hsubV : Subset (o.Icc c d) V)
    {S : Set X} (hSsub : Subset S (o.Icc c d)) (hSne : Nonempty S) :
    ∃ m, o.Icc c d m ∧ (∀ s, S s → o.le s m) ∧ (∀ u, (∀ s, S s → o.le s u) → o.le m u) := by
  apply Classical.byContradiction
  intro hnolub
  let A : Set X := fun y => V y ∧ ∃ s, S s ∧ o.le y s
  let B : Set X := fun y => V y ∧ ∀ s, S s → o.lt s y
  let UA : Set X := iUnion (fun s : {s // S s} => o.Iio s.val)
  let UB : Set X := iUnion (fun b : {b // B b} => o.Ioi b.val)
  have hUAo : IsOpen UA := isOpen_iUnion (fun s => ho.isOpen_Iio s.val)
  have hUBo : IsOpen UB := isOpen_iUnion (fun b => ho.isOpen_Ioi b.val)
  -- `S` has no maximum element (else that maximum is a lub in `Icc c d`)
  have hnomax : ∀ s, S s → ∃ s', S s' ∧ o.lt s s' := by
    intro s hs
    apply Classical.byContradiction
    intro hno
    apply hnolub
    refine ⟨s, hSsub s hs, ?_, fun u hu => hu s hs⟩
    intro t ht
    rcases o.lt_or_le s t with hlt | hle
    · exact False.elim (hno ⟨t, ht, hlt⟩)
    · exact hle
  -- `A ⊆ UA`
  have hA_sub : Subset A UA := by
    rintro y ⟨_, s, hs, hys⟩
    rcases hnomax s hs with ⟨s', hs', hss'⟩
    exact ⟨⟨s', hs'⟩, o.lt_of_le_of_lt hys hss'⟩
  -- `B ⊆ UB`
  have hB_sub : Subset B UB := by
    rintro y ⟨hyV, hyB⟩
    -- `y` cannot be a lub of `S`
    have hnotlub : ∃ b, (∀ s, S s → o.le s b) ∧ o.lt b y := by
      apply Classical.byContradiction
      intro hall
      -- Every upper bound `u` of `S` satisfies `y ≤ u`
      have hymin : ∀ u, (∀ s, S s → o.le s u) → o.le y u := fun u hu =>
        (o.lt_or_le u y).resolve_left (fun hlt => hall ⟨u, hu, hlt⟩)
      -- Then `y ∈ Icc c d` (since `c ≤ s < y` and `d` is an upper bound of `S`)
      rcases hSne with ⟨s0, hs0⟩
      have hcy : o.le c y := o.le_trans c s0 y (hSsub s0 hs0).1 (hyB s0 hs0).1
      have hyd : o.le y d := hymin d (fun s hs => (hSsub s hs).2)
      exact hnolub ⟨y, ⟨hcy, hyd⟩, fun s hs => (hyB s hs).1, hymin⟩
    rcases hnotlub with ⟨b, hb_ub, hby⟩
    -- Note `b ∈ V` since `s0 ≤ b < y` with `s0, y ∈ V`
    rcases hSne with ⟨s0, hs0⟩
    have hbV : V b := ordConnected_of_isPreconnected ho hVc (hsubV s0 (hSsub s0 hs0)) hyV
      (hb_ub s0 hs0) hby.1
    -- `b` cannot be in `S` (else `b` is a maximum of `S`)
    have hbB : B b := by
      refine ⟨hbV, fun s hs => ⟨hb_ub s hs, fun heq => ?_⟩⟩
      rcases hnomax s hs with ⟨s', hs', hss'⟩
      exact o.not_lt_of_le (heq ▸ hb_ub s' hs') hss'
    exact ⟨⟨b, hbB⟩, hby⟩
  -- `V ⊆ UA ∪ UB`
  have hVsub : Subset V (union UA UB) := by
    intro y hyV
    by_cases h : ∃ s, S s ∧ o.le y s
    · exact Or.inl (hA_sub y ⟨hyV, h⟩)
    · refine Or.inr (hB_sub y ⟨hyV, fun s hs => (o.lt_or_le s y).resolve_right (fun hle => h ⟨s, hs, hle⟩)⟩)
  -- `V ∩ UA` is nonempty (take any `s0 ∈ S`)
  have hneA : Nonempty (inter V UA) := by
    rcases hSne with ⟨s0, hs0⟩
    exact ⟨s0, hsubV s0 (hSsub s0 hs0), hA_sub s0 ⟨hsubV s0 (hSsub s0 hs0), s0, hs0, o.le_refl s0⟩⟩
  -- `V ∩ UB` is nonempty (take `d`, which is in `B`)
  have hdB : B d := by
    refine ⟨hsubV d ⟨hcd, o.le_refl d⟩, fun s hs => ⟨(hSsub s hs).2, fun heq => ?_⟩⟩
    rcases hnomax s hs with ⟨s', hs', hss'⟩
    exact o.not_lt_of_le (heq ▸ (hSsub s' hs').2) hss'
  have hneB : Nonempty (inter V UB) := ⟨d, hsubV d ⟨hcd, o.le_refl d⟩, hB_sub d hdB⟩
  -- Yet `UA ∩ UB = ∅`!
  rcases hVc UA UB hUAo hUBo hVsub hneA hneB with ⟨z, _, ⟨⟨s, hs⟩, hzs⟩, ⟨⟨b, hb⟩, hbz⟩⟩
  have hsb : o.lt s b := hb.2 s hs
  exact o.not_lt_of_le (o.lt_trans hsb hbz).1 hzs

/-- Heine-Borel for a gap-free closed interval `Icc c d` inside a connected subset `V` of a LOTS. -/
theorem isCompact_Icc_of_preconnected (ho : OrderTop X o) {V : Set X} (hVc : IsPreconnected V)
    {c d : X} (hcd : o.le c d) (hsubV : Subset (o.Icc c d) V) :
    IsCompact (o.Icc c d) := by
  intro C hCo hCcov
  let E : Set X := fun x =>
    o.Icc c d x ∧ ∃ F : Set (Set X), Subset F C ∧ Finite F ∧ Subset (o.Icc c x) (sUnion F)
  have hcE : E c := by
    rcases hCcov c ⟨o.le_refl c, hcd⟩ with ⟨U, hUC, hUc⟩
    refine ⟨⟨o.le_refl c, hcd⟩, singleton U, fun v hv => hv ▸ hUC, finite_singleton U, ?_⟩
    intro y ⟨hcy, hyc⟩
    exact ⟨U, rfl, (o.le_antisymm c y hcy hyc) ▸ hUc⟩
  rcases lub_in_Icc_of_preconnected ho hVc hcd hsubV (fun _ hx => hx.1) ⟨c, hcE⟩ with
    ⟨m, hmIcc, hm_ub, hm_min⟩
  -- Helper: union of a finite subfamily and one set `U ∈ C` is finite and in `C`
  have hadd : ∀ {F : Set (Set X)} {U : Set X}, Subset F C → Finite F → C U →
      ∃ F', Subset F' C ∧ Finite F' ∧ Subset (union (sUnion F) U) (sUnion F') := by
    intro F U hFC ⟨k, f, hf⟩ hUC
    let F' : Set (Set X) := fun v => F v ∨ v = U
    refine ⟨F', fun v hv => hv.elim (hFC v) (fun h => h ▸ hUC), ?_, ?_⟩
    · refine ⟨k + 1, fun i => if h : i.val < k then f ⟨i.val, h⟩ else U, ?_⟩
      intro v hv
      rcases hv with hvF | rfl
      · rcases hf v hvF with ⟨i, hi⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
        simp [i.isLt, hi]
      · refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
        simp
    · rintro z (⟨v, hvF, hvz⟩ | hUz)
      · exact ⟨v, Or.inl hvF, hvz⟩
      · exact ⟨U, Or.inr rfl, hUz⟩
  -- Pick `Um ∈ C` containing `m`
  rcases hCcov m hmIcc with ⟨Um, hUmC, hUmm⟩
  -- Step 1: Show `m ∈ E`
  have hmE : E m := by
    by_cases hcm : c = m
    · exact hcm ▸ hcE
    · have hcltm : o.lt c m := ⟨hmIcc.1, hcm⟩
      -- Extract `p < m` such that `Ioc p m ⊆ Um`
      have hleft : ∃ p, o.lt p m ∧ Subset (o.Ioc p m) Um := by
        rcases ho.nhds_basis Um m (hCo Um hUmC) hUmm with huniv | ⟨a, ham, ha⟩ | ⟨b, hmb, hb⟩ | ⟨a, b, ham, hmb, hab⟩
        · exact ⟨c, hcltm, fun y _ => huniv y trivial⟩
        · exact ⟨a, ham, fun y ⟨hay, _⟩ => ha y hay⟩
        · exact ⟨c, hcltm, fun y ⟨_, hym⟩ => hb y (o.lt_of_le_of_lt hym hmb)⟩
        · exact ⟨a, ham, fun y ⟨hay, hym⟩ => hab y ⟨hay, o.lt_of_le_of_lt hym hmb⟩⟩
      rcases hleft with ⟨p, hpm, hpUm⟩
      -- Since `p < m = sup E`, there exists `e ∈ E` with `p < e ≤ m`
      have hex_e : ∃ e, E e ∧ o.lt p e := by
        apply Classical.byContradiction
        intro hno
        have hp_ub : ∀ e, E e → o.le e p := fun e he =>
          (o.lt_or_le p e).resolve_left (fun hlt => hno ⟨e, he, hlt⟩)
        exact o.not_lt_of_le (hm_min p hp_ub) hpm
      rcases hex_e with ⟨e, heE, hpe⟩
      rcases heE.2 with ⟨Fe, hFeC, hFefin, hFecov⟩
      rcases hadd hFeC hFefin hUmC with ⟨Fm, hFmC, hFmfin, hFmsub⟩
      refine ⟨hmIcc, Fm, hFmC, hFmfin, ?_⟩
      intro y ⟨hcy, hym⟩
      rcases o.le_total y e with hye | hey
      · exact hFmsub y (Or.inl (hFecov y ⟨hcy, hye⟩))
      · exact hFmsub y (Or.inr (hpUm y ⟨o.lt_of_lt_of_le hpe hey, hym⟩))
  -- Step 2: Show `m = d`
  have hmd : m = d := by
    apply Classical.byContradiction
    intro hne
    have hmltd : o.lt m d := ⟨hmIcc.2, hne⟩
    -- Extract `q` with `m < q ≤ d` and `Ico m q ⊆ Um`
    have hright : ∃ q, o.lt m q ∧ o.le q d ∧ Subset (o.Ico m q) Um := by
      rcases ho.nhds_basis Um m (hCo Um hUmC) hUmm with huniv | ⟨a, ham, ha⟩ | ⟨b, hmb, hb⟩ | ⟨a, b, ham, hmb, hab⟩
      · exact ⟨d, hmltd, o.le_refl d, fun y _ => huniv y trivial⟩
      · exact ⟨d, hmltd, o.le_refl d, fun y ⟨hmy, _⟩ => ha y (o.lt_of_lt_of_le ham hmy)⟩
      · rcases o.le_total b d with hbd | hdb
        · exact ⟨b, hmb, hbd, fun y ⟨_, hyb⟩ => hb y hyb⟩
        · exact ⟨d, hmltd, o.le_refl d, fun y ⟨_, hyd⟩ => hb y (o.lt_of_lt_of_le hyd hdb)⟩
      · rcases o.le_total b d with hbd | hdb
        · exact ⟨b, hmb, hbd, fun y ⟨hmy, hyb⟩ => hab y ⟨o.lt_of_lt_of_le ham hmy, hyb⟩⟩
        · exact ⟨d, hmltd, o.le_refl d, fun y ⟨hmy, hyd⟩ => hab y ⟨o.lt_of_lt_of_le ham hmy, o.lt_of_lt_of_le hyd hdb⟩⟩
    rcases hright with ⟨q, hmq, hqd, hqUm⟩
    rcases hmE.2 with ⟨Fm, hFmC, hFmfin, hFmcov⟩
    by_cases hmid : ∃ y, o.lt m y ∧ o.lt y q
    · rcases hmid with ⟨y, hmy, hyq⟩
      rcases hadd hFmC hFmfin hUmC with ⟨Fy, hFyC, hFyfin, hFysub⟩
      have hyE : E y := by
        refine ⟨⟨o.le_trans c m y hmIcc.1 hmy.1, o.le_trans y q d hyq.1 hqd⟩, Fy, hFyC, hFyfin, ?_⟩
        intro z ⟨hcz, hzy⟩
        rcases o.le_total z m with hzm | hmz
        · exact hFysub z (Or.inl (hFmcov z ⟨hcz, hzm⟩))
        · exact hFysub z (Or.inr (hqUm z ⟨hmz, o.lt_of_le_of_lt hzy hyq⟩))
      exact o.not_lt_of_le (hm_ub y hyE) hmy
    · -- No point strictly between `m` and `q`, so `Icc c q = Icc c m ∪ {q}`
      have hqIcc : o.Icc c d q := ⟨o.le_trans c m q hmIcc.1 hmq.1, hqd⟩
      rcases hCcov q hqIcc with ⟨Uq, hUqC, hUqq⟩
      rcases hadd hFmC hFmfin hUqC with ⟨Fq, hFqC, hFqfin, hFqsub⟩
      have hqE : E q := by
        refine ⟨hqIcc, Fq, hFqC, hFqfin, ?_⟩
        intro z ⟨hcz, hzq⟩
        rcases o.le_total z m with hzm | hmz
        · exact hFqsub z (Or.inl (hFmcov z ⟨hcz, hzm⟩))
        · by_cases hzqeq : z = q
          · exact hFqsub z (Or.inr (hzqeq ▸ hUqq))
          · by_cases hzmeq : m = z
            · exact hFqsub z (Or.inl (hFmcov z ⟨hcz, hzmeq ▸ o.le_refl m⟩))
            · exact False.elim (hmid ⟨z, ⟨hmz, hzmeq⟩, ⟨hzq, hzqeq⟩⟩)
      exact o.not_lt_of_le (hm_ub q hqE) hmq
  rw [← hmd]
  exact hmE.2

/-- Every locally connected LOTS is locally compact (every open nbhd contains a compact closed interval nbhd). -/
theorem locallyCompact_of_lots_of_locallyConnected (ho : OrderTop X o) (hlc : LocallyConnectedSpace X) :
    LocallyCompactSpace X := by
  intro x U hUo hUx
  rcases hlc x U hUo hUx with ⟨V, hVo, hVx, hVU, hVc⟩
  by_cases hL : ∃ a, V a ∧ o.lt a x
  · rcases hL with ⟨a, haV, hax⟩
    by_cases hR : ∃ b, V b ∧ o.lt x b
    · rcases hR with ⟨b, hbV, hxb⟩
      have hsubV : Subset (o.Icc a b) V := fun y ⟨hay, hyb⟩ =>
        ordConnected_of_isPreconnected ho hVc haV hbV hay hyb
      refine ⟨o.Icc a b, o.Ioo a b, orderTop_isOpen_Ioo ho a b, ⟨hax, hxb⟩,
        fun _ ⟨h1, h2⟩ => ⟨h1.1, h2.1⟩, fun y hy => hVU y (hsubV y hy),
        isCompact_Icc_of_preconnected ho hVc (o.le_trans a x b hax.1 hxb.1) hsubV⟩
    · have hsubV : Subset (o.Icc a x) V := fun y ⟨hay, hyx⟩ =>
        ordConnected_of_isPreconnected ho hVc haV hVx hay hyx
      refine ⟨o.Icc a x, inter V (o.Ioi a),
        isOpen_inter hVo (ho.isOpen_Ioi a), ⟨hVx, hax⟩,
        fun y ⟨hyV, hay⟩ => ⟨hay.1, (o.lt_or_le x y).resolve_left (fun h => hR ⟨y, hyV, h⟩)⟩,
        fun y hy => hVU y (hsubV y hy),
        isCompact_Icc_of_preconnected ho hVc hax.1 hsubV⟩
  · by_cases hR : ∃ b, V b ∧ o.lt x b
    · rcases hR with ⟨b, hbV, hxb⟩
      have hsubV : Subset (o.Icc x b) V := fun y ⟨hxy, hyb⟩ =>
        ordConnected_of_isPreconnected ho hVc hVx hbV hxy hyb
      refine ⟨o.Icc x b, inter V (o.Iio b),
        isOpen_inter hVo (ho.isOpen_Iio b), ⟨hVx, hxb⟩,
        fun y ⟨hyV, hyb⟩ => ⟨(o.lt_or_le y x).resolve_left (fun h => hL ⟨y, hyV, h⟩), hyb.1⟩,
        fun y hy => hVU y (hsubV y hy),
        isCompact_Icc_of_preconnected ho hVc hxb.1 hsubV⟩
    · have hsubV : Subset (o.Icc x x) V := fun y ⟨h1, h2⟩ =>
        (o.le_antisymm x y h1 h2) ▸ hVx
      refine ⟨o.Icc x x, V, hVo, hVx,
        fun y hyV => ⟨(o.lt_or_le y x).resolve_left (fun h => hL ⟨y, hyV, h⟩),
                      (o.lt_or_le x y).resolve_left (fun h => hR ⟨y, hyV, h⟩)⟩,
        fun y hy => hVU y (hsubV y hy),
        isCompact_Icc_of_preconnected ho hVc (o.le_refl x) hsubV⟩

theorem isCompact_closed_subset {K L : Set X} (hK : IsCompact K) (hLcl : IsClosed L)
    (hLK : Subset L K) : IsCompact L := by
  intro C hCo hCcov
  let C' : Set (Set X) := fun u => C u ∨ u = compl L
  have hC'o : ∀ u, C' u → IsOpen u := fun u hu => hu.elim (hCo u) (fun h => h ▸ hLcl)
  have hC'cov : Subset K (sUnion C') := by
    intro x _
    by_cases hxL : L x
    · rcases hCcov x hxL with ⟨u, huC, hux⟩
      exact ⟨u, Or.inl huC, hux⟩
    · exact ⟨compl L, Or.inr rfl, hxL⟩
  rcases hK C' hC'o hC'cov with ⟨F', hF'C', hF'fin, hF'cov⟩
  let F : Set (Set X) := fun u => F' u ∧ C u
  refine ⟨F, fun _ h => h.2, finite_subset hF'fin (fun _ h => h.1), ?_⟩
  intro x hxL
  rcases hF'cov x (hLK x hxL) with ⟨u, huF', hux⟩
  rcases hF'C' u huF' with huC | rfl
  · exact ⟨u, ⟨huF', huC⟩, hux⟩
  · exact False.elim (hux hxL)

theorem isClosed_of_isCompact_t2 (hT2 : T2Space X) {K : Set X} (hK : IsCompact K) : IsClosed K := by
  change IsOpen (compl K)
  rw [isOpen_iff_forall_open_subset]
  intro x hnx
  have hsep : ∀ y : {y // K y}, ∃ U V, IsOpen U ∧ IsOpen V ∧ U x ∧ V y.val ∧ Disjoint U V :=
    fun y => hT2 x y.val (fun h => hnx (h ▸ y.property))
  let U : {y // K y} → Set X := fun y => Classical.choose (hsep y)
  let V : {y // K y} → Set X := fun y => Classical.choose (Classical.choose_spec (hsep y))
  have hUV : ∀ y, IsOpen (U y) ∧ IsOpen (V y) ∧ U y x ∧ V y y.val ∧ Disjoint (U y) (V y) :=
    fun y => Classical.choose_spec (Classical.choose_spec (hsep y))
  have hUo : ∀ y, IsOpen (U y) := fun y => (hUV y).1
  have hVo : ∀ y, IsOpen (V y) := fun y => (hUV y).2.1
  have hUx : ∀ y, U y x := fun y => (hUV y).2.2.1
  have hVy : ∀ y, V y y.val := fun y => (hUV y).2.2.2.1
  have hdisj : ∀ y, Disjoint (U y) (V y) := fun y => (hUV y).2.2.2.2
  let C : Set (Set X) := fun w => ∃ y : {y // K y}, V y = w
  rcases hK C (fun _ ⟨y, hy⟩ => hy ▸ hVo y) (fun y hy => ⟨V ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hVy ⟨y, hy⟩⟩) with
    ⟨F, hFC, ⟨n, f, hf⟩, hFcov⟩
  -- For each `i : Fin n`, pick `y_i` with `V y_i = f i` if `F (f i)`, else `univ`
  let W : Fin n → Set X := fun i =>
    if h : ∃ y : {y // K y}, V y = f i then U (Classical.choose h) else univ
  have hWo : ∀ i, IsOpen (W i) := fun i => by
    dsimp [W]
    by_cases h : ∃ y : {y // K y}, V y = f i
    · simp only [h, ↓reduceDIte]; exact hUo _
    · simp only [h, ↓reduceDIte]; exact isOpen_univ
  have hWx : ∀ i, W i x := fun i => by
    dsimp [W]
    by_cases h : ∃ y : {y // K y}, V y = f i
    · simp only [h, ↓reduceDIte]; exact hUx _
    · simp only [h, ↓reduceDIte]; trivial
  -- Finite intersection of `W i` over `Fin n` is open and contains `x`
  have hfin_inter : ∀ m (hm : m ≤ n),
      IsOpen (fun z => ∀ i : Fin n, i.val < m → W i z) := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : (fun z : X => ∀ i : Fin n, i.val < 0 → W i z) = univ :=
        set_ext fun _ => ⟨fun _ => trivial, fun _ i hi => False.elim (Nat.not_lt_zero _ hi)⟩
      rw [heq]; exact isOpen_univ
    | succ k ih =>
      intro hkn
      have hk : k < n := Nat.lt_of_succ_le hkn
      have heq : (fun z : X => ∀ i : Fin n, i.val < k + 1 → W i z) =
                 inter (fun z => ∀ i : Fin n, i.val < k → W i z) (W ⟨k, hk⟩) := by
        apply set_ext; intro z
        constructor
        · intro h; exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
        · rintro ⟨h1, h2⟩ i hi
          by_cases heq : i.val = k
          · have : i = ⟨k, hk⟩ := Fin.ext heq
            rw [this]; exact h2
          · exact h1 i (by omega)
      rw [heq]
      exact isOpen_inter (ih (Nat.le_of_lt hk)) (hWo ⟨k, hk⟩)
  refine ⟨fun z => ∀ i : Fin n, i.val < n → W i z, hfin_inter n (Nat.le_refl n),
    fun i _ => hWx i, ?_⟩
  intro z hz hKz
  rcases hFcov z hKz with ⟨w, hwF, hwz⟩
  rcases hf w hwF with ⟨i, hi⟩
  have hex : ∃ y : {y // K y}, V y = f i := by
    rcases hFC w hwF with ⟨y, rfl⟩; exact ⟨y, hi.symm⟩
  have hzW : U (Classical.choose hex) z := by
    have hzi := hz i i.isLt
    dsimp [W] at hzi
    simp only [hex, ↓reduceDIte] at hzi
    exact hzi
  have hzV : V (Classical.choose hex) z := by
    rw [Classical.choose_spec hex, hi]; exact hwz
  exact hdisj (Classical.choose hex) z ⟨hzW, hzV⟩

/-- Every locally compact Hausdorff space is locally relatively compact. -/
theorem locallyRelativelyCompact_of_locallyCompact_t2
    (hT2 : T2Space X) (hlk : LocallyCompactSpace X) : LocallyRelativelyCompactSpace X := by
  intro x
  rcases hlk x univ isOpen_univ trivial with ⟨K, V, hVo, hVx, hVK, _, hKc⟩
  have hKcl : IsClosed K := isClosed_of_isCompact_t2 hT2 hKc
  have hsub : Subset (closure V) K := by
    intro y hy
    rw [← isClosed_iff_closure_eq.mp hKcl]
    intro U hUo hUy
    rcases hy U hUo hUy with ⟨z, hUz, hVz⟩
    exact ⟨z, hUz, hVK z hVz⟩
  have hclV_closed : IsClosed (closure V) := by
    rw [isClosed_iff_closure_eq]
    apply set_ext; intro y
    refine ⟨fun hy U hUo hUy => ?_, subset_closure _ y⟩
    rcases hy U hUo hUy with ⟨z, hUz, hzcl⟩
    exact hzcl U hUo hUz
  exact ⟨V, hVo, hVx, isCompact_closed_subset hKc hclV_closed hsub⟩

/-- Baire Category Theorem for locally compact Hausdorff spaces! -/
theorem baireSpace_of_locallyCompact_t2
    (hT2 : T2Space X) (hlk : LocallyCompactSpace X) : BaireSpace X := by
  intro f hfo hfd U hUo ⟨x0, hx0⟩
  -- Recursively construct nested compact closed sets `K n` with open `V n ⊆ K n`
  -- such that `K 0 ⊆ U` and `K (n+1) ⊆ V n ∩ f n` and `V n` is nonempty.
  have hstep : ∀ (W : Set X), IsOpen W → Nonempty W →
      ∃ K V, IsOpen V ∧ Nonempty V ∧ Subset V K ∧ Subset K W ∧ IsCompact K := by
    rintro W hWo ⟨w, hw⟩
    rcases hlk w W hWo hw with ⟨K, V, hVo, hVw, hVK, hKW, hKc⟩
    exact ⟨K, V, hVo, ⟨w, hVw⟩, hVK, hKW, hKc⟩
  -- Define `(K n, V n)` by recursion on `n : Nat`
  let State := { p : Set X × Set X // IsOpen p.2 ∧ Nonempty p.2 ∧ Subset p.2 p.1 ∧ IsCompact p.1 }
  have h0 : ∃ s : State, Subset s.val.1 U := by
    rcases hstep U hUo ⟨x0, hx0⟩ with ⟨K, V, hVo, hVne, hVK, hKU, hKc⟩
    exact ⟨⟨(K, V), hVo, hVne, hVK, hKc⟩, hKU⟩
  have hnext : ∀ (n : Nat) (s : State),
      ∃ s' : State, Subset s'.val.1 (inter s.val.2 (f n)) := by
    intro n s
    have hne : Nonempty (inter s.val.2 (f n)) := hfd n s.val.2 s.property.1 s.property.2.1
    have ho : IsOpen (inter s.val.2 (f n)) := isOpen_inter s.property.1 (hfo n)
    rcases hstep _ ho hne with ⟨K', V', hV'o, hV'ne, hV'K', hK'sub, hK'c⟩
    exact ⟨⟨(K', V'), hV'o, hV'ne, hV'K', hK'c⟩, hK'sub⟩
  let seq : Nat → State := Nat.rec (Classical.choose h0) (fun n s => Classical.choose (hnext n s))
  have hseq0 : Subset (seq 0).val.1 U := Classical.choose_spec h0
  have hseq_succ : ∀ n, Subset (seq (n + 1)).val.1 (inter (seq n).val.2 (f n)) :=
    fun n => Classical.choose_spec (hnext n (seq n))
  have hseq_mono : ∀ m n, m ≤ n → Subset (seq n).val.1 (seq m).val.1 := by
    intro m n hmn
    induction hmn with
    | refl => exact fun _ h => h
    | @step k _ ih =>
      intro z hz
      exact ih z ((seq k).property.2.2.1 z (hseq_succ k z hz).1)
  -- Show `⋂ n, (seq n).val.1` is nonempty by compactness of `(seq 0).val.1`!
  have hne_inter : Nonempty (iInter (fun n => (seq n).val.1)) := by
    apply Classical.byContradiction
    intro hemp
    let C : Set (Set X) := fun w => ∃ n, compl (seq n).val.1 = w
    have hCo : ∀ w, C w → IsOpen w := by
      rintro w ⟨n, rfl⟩
      exact isClosed_of_isCompact_t2 hT2 (seq n).property.2.2.2
    have hCcov : Subset (seq 0).val.1 (sUnion C) := by
      intro x _
      apply Classical.byContradiction
      intro hno
      apply hemp
      refine ⟨x, fun n => ?_⟩
      apply Classical.byContradiction
      intro hnx
      exact hno ⟨compl (seq n).val.1, ⟨n, rfl⟩, hnx⟩
    rcases (seq 0).property.2.2.2 C hCo hCcov with ⟨F, hFC, ⟨k, g, hg⟩, hFcov⟩
    -- Take max index `M` over the finite cover `F`
    let idx : Fin k → Nat := fun i =>
      if h : ∃ n, compl (seq n).val.1 = g i then Classical.choose h else 0
    have hmax_ex : ∀ m (hm : m ≤ k), ∃ M, ∀ i : Fin k, i.val < m → idx i ≤ M := by
      intro m
      induction m with
      | zero => intro _; exact ⟨0, fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
      | succ j ih =>
        intro hjk
        rcases ih (Nat.le_of_lt hjk) with ⟨M, hM⟩
        refine ⟨max M (idx ⟨j, hjk⟩), fun i hi => ?_⟩
        by_cases heq : i.val = j
        · have : i = ⟨j, hjk⟩ := Fin.ext heq
          rw [this]; exact Nat.le_max_right _ _
        · exact Nat.le_trans (hM i (by omega)) (Nat.le_max_left _ _)
    rcases hmax_ex k (Nat.le_refl k) with ⟨M, hM⟩
    rcases (seq M).property.2.1 with ⟨z, hzV⟩
    have hzM : (seq M).val.1 z := (seq M).property.2.2.1 z hzV
    have hz0 : (seq 0).val.1 z := hseq_mono 0 M (Nat.zero_le M) z hzM
    rcases hFcov z hz0 with ⟨w, hwF, hwz⟩
    rcases hg w hwF with ⟨i, hi⟩
    have hex : ∃ n, compl (seq n).val.1 = g i := by
      rcases hFC w hwF with ⟨n, rfl⟩; exact ⟨n, hi.symm⟩
    have hidx : idx i = Classical.choose hex := by dsimp [idx]; simp only [hex, ↓reduceDIte]
    have hle : Classical.choose hex ≤ M := hidx ▸ hM i i.isLt
    have hzn : (seq (Classical.choose hex)).val.1 z := hseq_mono _ M hle z hzM
    have hcompl : compl (seq (Classical.choose hex)).val.1 z := by
      rw [Classical.choose_spec hex, hi]; exact hwz
    exact hcompl hzn
  rcases hne_inter with ⟨z, hz⟩
  refine ⟨z, hseq0 z (hz 0), fun n => (hseq_succ n z (hz (n + 1))).2⟩

/-- Every first-countable space is sequential. -/
theorem sequential_of_firstCountable {X : Type u} [TopSpace X] (h1 : FirstCountableTopology X) :
    SequentialSpace X := by
  intro s hs
  rw [isOpen_iff_forall_open_subset]
  intro x hxs
  rcases h1 x with ⟨B, hBo, hBbase⟩
  -- Build a shrinking nested basis `D n := B 0 ∩ ... ∩ B n`
  let D : Nat → Set X := Nat.rec (B 0) (fun n acc => inter acc (B (n + 1)))
  have hDo : ∀ n, IsOpen (D n) := by
    intro n; induction n with
    | zero => exact (hBo 0).1
    | succ k ih => exact isOpen_inter ih (hBo (k + 1)).1
  have hDx : ∀ n, D n x := by
    intro n; induction n with
    | zero => exact (hBo 0).2
    | succ k ih => exact ⟨ih, (hBo (k + 1)).2⟩
  have hDsubB : ∀ n m, m ≤ n → Subset (D n) (B m) := by
    intro n m hmn
    induction hmn with
    | refl =>
      cases m with
      | zero => exact fun _ h => h
      | succ k => exact fun _ h => h.2
    | @step k _ ih =>
      intro z hz; exact ih z hz.1
  -- If no `D n` is contained in `s`, pick `u n ∈ D n \ s`; then `u → x`, contradicting `IsSeqOpen s`
  apply Classical.byContradiction
  intro hno
  have hnot_sub : ∀ n, ∃ y, D n y ∧ ¬ s y := by
    intro n
    apply Classical.byContradiction
    intro hall
    apply hno
    refine ⟨D n, hDo n, hDx n, fun y hy => ?_⟩
    apply Classical.byContradiction
    intro hny
    exact hall ⟨y, hy, hny⟩
  let u : Nat → X := fun n => Classical.choose (hnot_sub n)
  have huD : ∀ n, D n (u n) := fun n => (Classical.choose_spec (hnot_sub n)).1
  have huns : ∀ n, ¬ s (u n) := fun n => (Classical.choose_spec (hnot_sub n)).2
  have htends : SeqTendsTo u x := by
    intro U hUo hUx
    rcases hBbase U hUo hUx with ⟨N, hBN⟩
    exact ⟨N, fun n hNn => hBN (u n) (hDsubB n N hNn (u n) (huD n))⟩
  rcases hs u x htends hxs with ⟨N, hN⟩
  exact huns N (hN N (Nat.le_refl N))

/-- In a LOTS, `LocallyPathConnected` implies `FirstCountableTopology`! -/
theorem firstCountable_of_lots_of_locallyArcConnected (ho : OrderTop X o) (RM : RealLineModel)
    (hlac : LocallyArcConnectedSpace RM X) : FirstCountableTopology X := by
  letI : TopSpace RM.R := RM.instTop
  intro x
  -- Construct a countable left basis `L : Nat → Set X` (open sets containing `x` shrinking on the left)
  have hLeft : ∃ L : Nat → Set X, (∀ n, IsOpen (L n) ∧ L n x) ∧
      ∀ a, o.lt a x → ∃ n, Subset (L n) (o.Ioi a) := by
    by_cases hlim : ∀ a, o.lt a x → ∃ y, o.lt a y ∧ o.lt y x
    · by_cases hhas_below : ∃ a, o.lt a x
      · -- `x` is a left limit point: use a path inside an open path-connected nbhd `V` of `x`
        rcases hlac.locallyPathConnected x univ isOpen_univ trivial with
          ⟨V, hVo, hVx, _, hVpath⟩
        have haV : ∃ a, V a ∧ o.lt a x := by
          rcases ho.nhds_basis V x hVo hVx with huniv | ⟨a, hax, ha⟩ | ⟨b, hxb, hb⟩ | ⟨a, b, hax, hxb, hab⟩
          · rcases hhas_below with ⟨a, hax⟩; exact ⟨a, huniv a trivial, hax⟩
          · rcases hlim a hax with ⟨y, hay, hyx⟩; exact ⟨y, ha y hay, hyx⟩
          · rcases hhas_below with ⟨a, hax⟩
            exact ⟨a, hb a (o.lt_trans hax hxb), hax⟩
          · rcases hlim a hax with ⟨y, hay, hyx⟩
            exact ⟨y, hab y ⟨hay, o.lt_trans hyx hxb⟩, hyx⟩
        rcases haV with ⟨a, haV, hax⟩
        rcases hVpath a x haV hVx with ⟨γ, hγc, hγ0, hγ1, _⟩
        let S : Set RM.R := preimage γ (o.Ici x)
        have hScl : @IsClosed RM.R RM.instTop S := by
          have heq : compl S = preimage γ (compl (o.Ici x)) := rfl
          change @IsOpen RM.R RM.instTop (compl S)
          rw [heq]
          exact hγc _ (orderTop_isClosed_Ici ho x)
        have hSne : ∃ t, RM.le RM.zero t ∧ RM.le t RM.one ∧ S t :=
          ⟨RM.one, RM.zero_lt_one.1, RM.le_refl _, by dsimp [S, preimage, LinOrder.Ici]; rw [hγ1]; exact o.le_refl x⟩
        rcases RM.closed_unit_has_min S hScl hSne with ⟨t0, ht0_0, ht0_1, ht0_S, ht0_min⟩
        have ht0_ne0 : t0 ≠ RM.zero := by
          intro h0
          have hle : o.le x a := by rw [← hγ0, ← h0]; exact ht0_S
          exact o.not_lt_of_le hle hax
        rcases RM.left_seq t0 ⟨ht0_0, ht0_ne0⟩ ht0_1 with ⟨q, hq_lt, hq_tends⟩
        -- For every `n`, `γ (q n) < x` (since `q n < t0` and `t0` is the min of `S ∩ [0, 1]`)
        have hγq_lt : ∀ n, o.lt (γ (q n)) x := by
          intro n
          have hnotS : ¬ S (q n) := fun hSq =>
            (hq_lt n).2.2 (RM.le_antisymm _ _ (hq_lt n).2.1
              (ht0_min (q n) (hq_lt n).1 (RM.le_trans _ _ _ (hq_lt n).2.1 ht0_1) hSq))
          exact (o.lt_or_le (γ (q n)) x).resolve_right hnotS
        -- Also `γ t0 = x` (otherwise `x < γ t0`, so continuity pulls back `Ioi x` to some `q n`, contradicting `γ (q n) < x`)
        have hγt0 : γ t0 = x := by
          apply o.le_antisymm _ _ _ ht0_S
          apply Classical.byContradiction
          intro hnotle
          have hgt : o.lt x (γ t0) := (o.lt_or_le x (γ t0)).resolve_right hnotle
          rcases hq_tends (preimage γ (o.Ioi x)) (hγc _ (ho.isOpen_Ioi x)) hgt with ⟨N, hN⟩
          exact o.not_lt_of_le (hN N (Nat.le_refl N)).1 (hγq_lt N)
        refine ⟨fun n => o.Ioi (γ (q n)), fun n => ⟨ho.isOpen_Ioi _, hγq_lt n⟩, ?_⟩
        intro u hux
        have huγ : (preimage γ (o.Ioi u)) t0 := by
          dsimp [preimage, LinOrder.Ioi]; rw [hγt0]; exact hux
        rcases hq_tends (preimage γ (o.Ioi u)) (hγc _ (ho.isOpen_Ioi u)) huγ with ⟨N, hN⟩
        exact ⟨N, fun y hy => o.lt_trans (hN N (Nat.le_refl N)) hy⟩
      · refine ⟨fun _ => univ, fun _ => ⟨isOpen_univ, trivial⟩,
          fun a hax => False.elim (hhas_below ⟨a, hax⟩)⟩
    · -- `¬ ∀ a < x, ∃ y, a < y < x`, so there exists an immediate predecessor `p < x` with `Ioi p = Ici x`
      have hpred : ∃ p, o.lt p x ∧ ∀ y, o.lt p y → o.le x y := by
        apply Classical.byContradiction
        intro hno
        apply hlim; intro a hax
        apply Classical.byContradiction
        intro hnomid
        apply hno; refine ⟨a, hax, fun y hay => ?_⟩
        exact (o.lt_or_le y x).resolve_left (fun hyx => hnomid ⟨y, hay, hyx⟩)
      rcases hpred with ⟨p, hpx, hpmax⟩
      refine ⟨fun _ => o.Ioi p, fun _ => ⟨ho.isOpen_Ioi p, hpx⟩, ?_⟩
      intro a hax
      exact ⟨0, fun y hpy => o.lt_of_lt_of_le hax (hpmax y hpy)⟩
  -- Symmetric countable right basis `R : Nat → Set X`
  have hRight : ∃ R : Nat → Set X, (∀ n, IsOpen (R n) ∧ R n x) ∧
      ∀ b, o.lt x b → ∃ n, Subset (R n) (o.Iio b) := by
    by_cases hlim : ∀ b, o.lt x b → ∃ y, o.lt x y ∧ o.lt y b
    · by_cases hhas_above : ∃ b, o.lt x b
      · rcases hlac.locallyPathConnected x univ isOpen_univ trivial with
          ⟨V, hVo, hVx, _, hVpath⟩
        have hbV : ∃ b, V b ∧ o.lt x b := by
          rcases ho.nhds_basis V x hVo hVx with huniv | ⟨a, hax, ha⟩ | ⟨b, hxb, hb⟩ | ⟨a, b, hax, hxb, hab⟩
          · rcases hhas_above with ⟨b, hxb⟩; exact ⟨b, huniv b trivial, hxb⟩
          · rcases hhas_above with ⟨b, hxb⟩
            exact ⟨b, ha b (o.lt_trans hax hxb), hxb⟩
          · rcases hlim b hxb with ⟨y, hxy, hyb⟩; exact ⟨y, hb y hyb, hxy⟩
          · rcases hlim b hxb with ⟨y, hxy, hyb⟩
            exact ⟨y, hab y ⟨o.lt_trans hax hxy, hyb⟩, hxy⟩
        rcases hbV with ⟨b, hbV, hxb⟩
        rcases hVpath x b hVx hbV with ⟨γ, hγc, hγ0, hγ1, _⟩
        let S : Set RM.R := preimage γ (o.Iic x)
        have hScl : @IsClosed RM.R RM.instTop S := by
          have heq : compl S = preimage γ (compl (o.Iic x)) := rfl
          change @IsOpen RM.R RM.instTop (compl S)
          rw [heq]
          exact hγc _ (orderTop_isClosed_Iic ho x)
        have hSne : ∃ t, RM.le RM.zero t ∧ RM.le t RM.one ∧ S t :=
          ⟨RM.zero, RM.le_refl _, RM.zero_lt_one.1, by dsimp [S, preimage, LinOrder.Iic]; rw [hγ0]; exact o.le_refl x⟩
        rcases RM.closed_unit_has_max S hScl hSne with ⟨t0, ht0_0, ht0_1, ht0_S, ht0_max⟩
        have ht0_ne1 : t0 ≠ RM.one := by
          intro h1
          have hle : o.le b x := by rw [← hγ1, ← h1]; exact ht0_S
          exact o.not_lt_of_le hle hxb
        rcases RM.right_seq t0 ht0_0 ⟨ht0_1, ht0_ne1⟩ with ⟨q, hq_gt, hq_tends⟩
        have hγq_gt : ∀ n, o.lt x (γ (q n)) := by
          intro n
          have hnotS : ¬ S (q n) := fun hSq =>
            (hq_gt n).2.1 (RM.le_antisymm _ _ (hq_gt n).1
              (ht0_max (q n) (RM.le_trans _ _ _ ht0_0 (hq_gt n).1) (hq_gt n).2.2 hSq)).symm
          exact (o.lt_or_le x (γ (q n))).resolve_right hnotS
        have hγt0 : γ t0 = x := by
          apply o.le_antisymm _ _ ht0_S
          apply Classical.byContradiction
          intro hnotle
          have hlt : o.lt (γ t0) x := (o.lt_or_le (γ t0) x).resolve_right hnotle
          rcases hq_tends (preimage γ (o.Iio x)) (hγc _ (ho.isOpen_Iio x)) hlt with ⟨N, hN⟩
          exact o.not_lt_of_le (hN N (Nat.le_refl N)).1 (hγq_gt N)
        refine ⟨fun n => o.Iio (γ (q n)), fun n => ⟨ho.isOpen_Iio _, hγq_gt n⟩, ?_⟩
        intro u hxu
        have huγ : (preimage γ (o.Iio u)) t0 := by
          dsimp [preimage, LinOrder.Iio]; rw [hγt0]; exact hxu
        rcases hq_tends (preimage γ (o.Iio u)) (hγc _ (ho.isOpen_Iio u)) huγ with ⟨N, hN⟩
        exact ⟨N, fun y hy => o.lt_trans hy (hN N (Nat.le_refl N))⟩
      · refine ⟨fun _ => univ, fun _ => ⟨isOpen_univ, trivial⟩,
          fun b hxb => False.elim (hhas_above ⟨b, hxb⟩)⟩
    · have hsucc : ∃ q, o.lt x q ∧ ∀ y, o.lt y q → o.le y x := by
        apply Classical.byContradiction
        intro hno
        apply hlim; intro b hxb
        apply Classical.byContradiction
        intro hnomid
        apply hno; refine ⟨b, hxb, fun y hyb => ?_⟩
        exact (o.lt_or_le x y).resolve_left (fun hxy => hnomid ⟨y, hxy, hyb⟩)
      rcases hsucc with ⟨q, hxq, hqmin⟩
      refine ⟨fun _ => o.Iio q, fun _ => ⟨ho.isOpen_Iio q, hxq⟩, ?_⟩
      intro b hxb
      exact ⟨0, fun y hyq => o.lt_of_le_of_lt (hqmin y hyq) hxb⟩
  -- Combine `L` and `R` using Cantor pairing `pairNat`!
  rcases hLeft with ⟨L, hLo, hLsub⟩
  rcases hRight with ⟨R, hRo, hRsub⟩
  -- Define `B k := L a ∩ R b` where `pairNat a b = k` (if any), else `univ`
  let B : Nat → Set X := fun k =>
    if h : ∃ p : Nat × Nat, pairNat p.1 p.2 = k then
      inter (L (Classical.choose h).1) (R (Classical.choose h).2)
    else univ
  refine ⟨B, fun k => ?_, fun U hUo hUx => ?_⟩
  · dsimp [B]
    by_cases h : ∃ p : Nat × Nat, pairNat p.1 p.2 = k
    · simp only [h, ↓reduceDIte]
      exact ⟨isOpen_inter (hLo _).1 (hRo _).1, (hLo _).2, (hRo _).2⟩
    · simp only [h, ↓reduceDIte]; exact ⟨isOpen_univ, trivial⟩
  · have hpair_eq : ∀ a b, B (pairNat a b) = inter (L a) (R b) := by
      intro a b
      have hex : ∃ p : Nat × Nat, pairNat p.1 p.2 = pairNat a b := ⟨(a, b), rfl⟩
      dsimp [B]; simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      rcases pairNat_inj hspec with ⟨h1, h2⟩
      rw [h1, h2]
    rcases ho.nhds_basis U x hUo hUx with huniv | ⟨a, hax, ha⟩ | ⟨b, hxb, hb⟩ | ⟨a, b, hax, hxb, hab⟩
    · exact ⟨0, fun y _ => huniv y trivial⟩
    · rcases hLsub a hax with ⟨n, hn⟩
      refine ⟨pairNat n 0, ?_⟩
      rw [hpair_eq n 0]
      exact fun y ⟨hyL, _⟩ => ha y (hn y hyL)
    · rcases hRsub b hxb with ⟨m, hm⟩
      refine ⟨pairNat 0 m, ?_⟩
      rw [hpair_eq 0 m]
      exact fun y ⟨_, hyR⟩ => hb y (hm y hyR)
    · rcases hLsub a hax with ⟨n, hn⟩
      rcases hRsub b hxb with ⟨m, hm⟩
      refine ⟨pairNat n m, ?_⟩
      rw [hpair_eq n m]
      exact fun y ⟨hyL, hyR⟩ => hab y ⟨hn y hyL, hm y hyR⟩

end OrderTopologyProofs

/-- Target TBE-OP-6998 (30 pts, Tier B/D2). -/
def Curated100Frontier6998 (RM : RealLineModel) : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    (∃ o : LinOrder X, OrderTop X o) ∧ LocallyArcConnectedSpace RM X ∧ ¬ LocallyCompactSpace X

/-- Target TBE-OP-7361 (30 pts, Tier B/D2). -/
def Curated100Frontier7361 : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    (∃ o : LinOrder X, OrderTop X o) ∧ LocallyConnectedSpace X ∧ ¬ LocallyRelativelyCompactSpace X

/-- Target TBE-OP-7203 (30 pts, Tier B/D2). -/
def Curated100Frontier7203 (RM : RealLineModel) : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    (∃ o : LinOrder X, OrderTop X o) ∧ LocallyArcConnectedSpace RM X ∧ ¬ SequentialSpace X

/-- Target TBE-OP-8033 (10 pts, Tier C/D2). -/
def Curated100Frontier8033 (RM : RealLineModel) : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    (∃ o : LinOrder X, OrderTop X o) ∧ LocallyArcConnectedSpace RM X ∧ ¬ BaireSpace X

/-- Target TBE-OP-8447 (10 pts, Tier C/D2). -/
def Curated100Frontier8447 : Prop :=
  ∃ (X : Type) (_ : TopSpace X),
    (∃ o : LinOrder X, OrderTop X o) ∧ LocallyConnectedSpace X ∧ ¬ BaireSpace X

theorem tbe_op_6998_disproved (RM : RealLineModel) : ¬ Curated100Frontier6998 RM := by
  rintro ⟨X, _, ⟨o, ho⟩, hlac, hnlk⟩
  exact hnlk (locallyCompact_of_lots_of_locallyConnected ho hlac.locallyConnected)

theorem tbe_op_7361_disproved : ¬ Curated100Frontier7361 := by
  rintro ⟨X, _, ⟨o, ho⟩, hlc, hnlrc⟩
  exact hnlrc (locallyRelativelyCompact_of_locallyCompact_t2
    (orderTop_t2 ho) (locallyCompact_of_lots_of_locallyConnected ho hlc))

theorem tbe_op_7203_disproved (RM : RealLineModel) : ¬ Curated100Frontier7203 RM := by
  rintro ⟨X, _, ⟨o, ho⟩, hlac, hnseq⟩
  exact hnseq (sequential_of_firstCountable (firstCountable_of_lots_of_locallyArcConnected ho RM hlac))

theorem tbe_op_8033_disproved (RM : RealLineModel) : ¬ Curated100Frontier8033 RM := by
  rintro ⟨X, _, ⟨o, ho⟩, hlac, hnbaire⟩
  exact hnbaire (baireSpace_of_locallyCompact_t2
    (orderTop_t2 ho) (locallyCompact_of_lots_of_locallyConnected ho hlac.locallyConnected))

theorem tbe_op_8447_disproved : ¬ Curated100Frontier8447 := by
  rintro ⟨X, _, ⟨o, ho⟩, hlc, hnbaire⟩
  exact hnbaire (baireSpace_of_locallyCompact_t2
    (orderTop_t2 ho) (locallyCompact_of_lots_of_locallyConnected ho hlc))

end Group4

#print axioms tbe_op_7452_disproved
#print axioms tbe_op_7453_disproved
#print axioms tbe_op_7094_disproved
#print axioms tbe_op_8516_disproved
#print axioms tbe_op_7005_proved
#print axioms tbe_op_7095_proved
#print axioms tbe_op_8749_proved
#print axioms tbe_op_9338_proved
#print axioms tbe_op_6998_disproved
#print axioms tbe_op_7361_disproved
#print axioms tbe_op_7203_disproved
#print axioms tbe_op_8033_disproved
#print axioms tbe_op_8447_disproved

end

end TBEProbe1341
