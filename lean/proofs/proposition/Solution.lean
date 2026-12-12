-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Lattices.FroeseGeorgePathCoverRankRefutation

open D5.S3.Combinatorics.Lattices.FroeseGeorgePathCoverRankRefutation
  (claim result rankCount)

private theorem froeseGeorgeRankCount_eq (P : Type) [PartialOrder P] [OrderBot P]
    [Fintype P] (k : ℕ) : rankCount P k = FroeseGeorgeQ1.rankCount P k := by
  unfold rankCount FroeseGeorgeQ1.rankCount
  apply Nat.card_congr
  exact
    { toFun := fun A => ⟨⟨A.val.family, A.val.compatible⟩, A.property⟩
      invFun := fun A => ⟨⟨A.val.family, A.val.compatible⟩, A.property⟩
      left_inv := by
        rintro ⟨⟨family, compatible⟩, rank_eq⟩
        rfl
      right_inv := by
        rintro ⟨⟨family, compatible⟩, rank_eq⟩
        rfl }

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  unfold claim
  intro P _ _ _
  have counts : rankCount P = FroeseGeorgeQ1.rankCount P :=
    funext (froeseGeorgeRankCount_eq P)
  rw [counts]
  change FroeseGeorgeQ1.LogConcave (FroeseGeorgeQ1.rankCount P) (FroeseGeorgeQ1.sourceHeight P) ∨
    FroeseGeorgeQ1.Unimodal (FroeseGeorgeQ1.rankCount P) (FroeseGeorgeQ1.sourceHeight P)
  exact h P
