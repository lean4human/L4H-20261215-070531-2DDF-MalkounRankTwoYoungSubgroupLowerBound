import Mathlib

open scoped BigOperators ComplexOrder


/-- All permutations that preserve every class of the given equivalence relation. -/
noncomputable def MalkounRankTwoYoung.classPreserving {n : ℕ} (r : Setoid (Fin n)) :
    Subgroup (Equiv.Perm (Fin n)) :=
  (MulAction.stabilizer (DomMulAct (Equiv.Perm (Fin n))) (Quotient.mk r)).unop

/-- The unnormalized cross-sum over two permutation subgroups. -/
noncomputable def MalkounRankTwoYoung.crossSum {n : ℕ} (G K : Subgroup (Equiv.Perm (Fin n)))
    (H : Matrix (Fin n) (Fin n) ℂ) : ℂ := by
  classical
  exact ∑ σ : G, ∑ τ : K, ∏ i, H (σ.val i) (τ.val i)


/-- The rank-two Young subgroup case of MathOverflow question 456248. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (r₁ r₂ : Setoid (Fin n)),
    ∃ c : ℝ, 0 < c ∧
      ∀ H : Matrix (Fin n) (Fin n) ℂ,
        H.IsHermitian → H.PosSemidef → H.rank = 2 →
          c * (∏ i, (H i i).re) ≤
            (MalkounRankTwoYoung.crossSum
              (MalkounRankTwoYoung.classPreserving r₁)
              (MalkounRankTwoYoung.classPreserving r₂) H).re
