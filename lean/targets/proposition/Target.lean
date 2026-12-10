import Mathlib

open scoped BigOperators

local instance FroeseGeorgeQ1.hasseQuiver (P : Type) [PartialOrder P] : Quiver P :=
  ⟨fun x y => PLift (x ⋖ y)⟩

/-- Saturated paths from the least element to a specified vertex. -/
abbrev FroeseGeorgeQ1.Path (P : Type) [PartialOrder P] [OrderBot P] (p : P) :=
  Quiver.Path (⊥ : P) p

instance FroeseGeorgeQ1.pathFinite {P : Type} [PartialOrder P] [OrderBot P] [Finite P]
    (p : P) : Finite (FroeseGeorgeQ1.Path P p) := by
  classical
  letI : Fintype P := Fintype.ofFinite P
  letI (x y : P) : Subsingleton (x ⟶ y) :=
    inferInstanceAs (Subsingleton (PLift (x ⋖ y)))
  have sorted (t : FroeseGeorgeQ1.Path P p) : t.toList.SortedGT := by
    rw [List.sortedGT_iff_pairwise, ← List.isChain_iff_pairwise]
    exact t.isChain_toList_nonempty.imp fun _ _ ⟨e⟩ => e.down.lt
  apply Finite.of_injective (fun t : FroeseGeorgeQ1.Path P p => t.toList.toFinset)
  intro t s equality
  apply Quiver.Path.toList_injective _ p
  apply (sorted t).eq_of_mem_iff (sorted s)
  intro x
  simpa only [List.mem_toFinset] using Finset.ext_iff.mp equality x

noncomputable instance FroeseGeorgeQ1.pathFintype (P : Type) [PartialOrder P] [OrderBot P]
    [Finite P] (p : P) : Fintype (FroeseGeorgeQ1.Path P p) := Fintype.ofFinite _

noncomputable instance FroeseGeorgeQ1.pathDecEq (P : Type) [PartialOrder P] [OrderBot P]
    (p : P) : DecidableEq (FroeseGeorgeQ1.Path P p) := Classical.decEq _

abbrev FroeseGeorgeQ1.Partition (P : Type) [PartialOrder P] [OrderBot P] [Fintype P]
    (p : P) := Finpartition (Finset.univ : Finset (FroeseGeorgeQ1.Path P p))

abbrev FroeseGeorgeQ1.Family (P : Type) [PartialOrder P] [OrderBot P] [Fintype P] :=
  ∀ p : P, FroeseGeorgeQ1.Partition P p

/-- Extending the paths of any block along a Hasse edge places them in one block. -/
def FroeseGeorgeQ1.Compatible (P : Type) [PartialOrder P] [OrderBot P] [Fintype P]
    (A : FroeseGeorgeQ1.Family P) : Prop :=
  ∀ ⦃x y : P⦄ (h : x ⋖ y) (C : Finset (FroeseGeorgeQ1.Path P x)),
    C ∈ (A x).parts → ∃ D ∈ (A y).parts, ∀ t ∈ C, t.cons ⟨h⟩ ∈ D

structure FroeseGeorgeQ1.Split (P : Type) [PartialOrder P] [OrderBot P] [Fintype P] where
  family : FroeseGeorgeQ1.Family P
  compatible : FroeseGeorgeQ1.Compatible P family

noncomputable def FroeseGeorgeQ1.sourceRank (P : Type) [PartialOrder P] [OrderBot P]
    [Fintype P] (A : FroeseGeorgeQ1.Split P) : ℕ :=
  ∑ p : P, ((A.family p).parts.card - 1)

noncomputable def FroeseGeorgeQ1.sourceHeight (P : Type) [PartialOrder P] [OrderBot P]
    [Fintype P] : ℕ := ∑ p : P, (Fintype.card (FroeseGeorgeQ1.Path P p) - 1)

noncomputable def FroeseGeorgeQ1.rankCount (P : Type) [PartialOrder P] [OrderBot P]
    [Fintype P] (k : ℕ) : ℕ :=
  Nat.card {A : FroeseGeorgeQ1.Split P // FroeseGeorgeQ1.sourceRank P A = k}

def FroeseGeorgeQ1.LogConcave (r : ℕ → ℕ) (height : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < height → r (k - 1) * r (k + 1) ≤ r k * r k

def FroeseGeorgeQ1.Unimodal (r : ℕ → ℕ) (height : ℕ) : Prop :=
  ∃ m : ℕ, m ≤ height ∧
    (∀ i j : ℕ, i ≤ j → j ≤ m → r i ≤ r j) ∧
    (∀ i j : ℕ, m ≤ i → i ≤ j → j ≤ height → r j ≤ r i)

def wishpool_target_prop : Prop :=
  ∀ (P : Type) [PartialOrder P] [OrderBot P] [Fintype P],
    FroeseGeorgeQ1.LogConcave (FroeseGeorgeQ1.rankCount P) (FroeseGeorgeQ1.sourceHeight P) ∨
      FroeseGeorgeQ1.Unimodal (FroeseGeorgeQ1.rankCount P) (FroeseGeorgeQ1.sourceHeight P)
