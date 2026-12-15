import Target

open scoped BigOperators ComplexOrder
open MalkounRankTwoYoung Finset Matrix

private def seedVectors : Matrix (Fin 2) (Fin 3) ℂ :=
  !![1, 1, 1; 0, 1, Complex.I]

/-- Repeat the same three columns in one two-dimensional space. -/
private def repeatedVectors (m : ℕ) : Matrix (Fin 2) (Fin (m * 3)) ℂ :=
  Matrix.of fun a i => seedVectors a ((finProdFinEquiv (n := 3)).symm i).2

private def repeatedGram (m : ℕ) : Matrix (Fin (m * 3)) (Fin (m * 3)) ℂ :=
  (repeatedVectors m)ᴴ * repeatedVectors m

private theorem repeatedGram_apply (m : ℕ) (j k : Fin m) (a b : Fin 3) :
    repeatedGram m (finProdFinEquiv (j, a)) (finProdFinEquiv (k, b)) =
      (seedVectorsᴴ * seedVectors) a b := by
  simp only [repeatedGram, repeatedVectors, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Equiv.symm_apply_apply]

private theorem repeatedGram_psd (m : ℕ) : (repeatedGram m).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (repeatedVectors m)

private theorem repeatedGram_rank (m : ℕ) (hm : 0 < m) : (repeatedGram m).rank = 2 := by
  unfold repeatedGram
  rw [Matrix.rank_conjTranspose_mul_self]
  apply le_antisymm (Matrix.rank_le_height _)
  let e : Fin 2 → Fin (m * 3) :=
    fun a => finProdFinEquiv (⟨0, hm⟩, a.castLE (by decide : 2 ≤ 3))
  have hminor : (repeatedVectors m).submatrix id e =
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    change seedVectors a ((finProdFinEquiv (n := 3)).symm
      (finProdFinEquiv (⟨0, hm⟩, b.castLE (by decide : 2 ≤ 3)))).2 = _
    rw [Equiv.symm_apply_apply]
    fin_cases a <;> fin_cases b <;> rfl
  have hrank : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).rank = 2 := by
    have hd : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
      simp [Matrix.det_fin_two]
    have he := Matrix.rank_mul_eq_left_of_det_ne_zero _ (1 : Matrix (Fin 2) (Fin 2) ℂ) hd
    simpa using he
  simpa only [hminor, hrank] using Matrix.rank_submatrix_le (repeatedVectors m) id e

private theorem repeatedGram_diagonal (m : ℕ) : (∏ i, ((repeatedGram m) i i).re) = (4 : ℝ)^m := by
  rw [← (finProdFinEquiv (n := 3)).prod_comp (fun i => ((repeatedGram m) i i).re)]
  simp only [repeatedGram_apply, Fintype.prod_prod_type, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  norm_num [seedVectors, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_succ, Fin.prod_univ_succ, Complex.mul_re]

private theorem mem_class_group {n : ℕ} (r : Setoid (Fin n)) (σ : Equiv.Perm (Fin n)) :
    σ ∈ classPreserving r ↔ ∀ i, r (σ i) i := by
  unfold classPreserving
  change DomMulAct.mk σ ∈ MulAction.stabilizer _ (Quotient.mk r) ↔ _
  rw [DomMulAct.mem_stabilizer_iff]
  change Quotient.mk r ∘ σ = Quotient.mk r ↔ _
  simp only [funext_iff, Function.comp_apply, Quotient.eq]

private def blockSetoid (m : ℕ) (r : Setoid (Fin 3)) : Setoid (Fin (m * 3)) :=
  Setoid.comap (finProdFinEquiv (n := 3)).symm ((⊥ : Setoid (Fin m)).prod r)

private def onBlock {m : ℕ} (σ : Equiv.Perm (Fin m × Fin 3))
    (hσ : ∀ p, (σ p).1 = p.1) (j : Fin m) : Equiv.Perm (Fin 3) where
  toFun i := (σ (j, i)).2
  invFun i := (σ.symm (j, i)).2
  left_inv i := by
    have he : (j, (σ (j, i)).2) = σ (j, i) :=
      Prod.ext (hσ (j, i)).symm rfl
    change (σ.symm (j, (σ (j, i)).2)).2 = i
    rw [he, σ.symm_apply_apply]
  right_inv i := by
    have hfirst : (σ.symm (j, i)).1 = j := by
      simpa only [σ.apply_symm_apply] using (hσ (σ.symm (j, i))).symm
    have he : (j, (σ.symm (j, i)).2) = σ.symm (j, i) :=
      Prod.ext hfirst.symm rfl
    change (σ (j, (σ.symm (j, i)).2)).2 = i
    rw [he, σ.apply_symm_apply]

private def assemble {m : ℕ} (r : Setoid (Fin 3)) (p : Fin m → classPreserving r) :
    classPreserving (blockSetoid m r) := by
  let e := finProdFinEquiv (m := m) (n := 3)
  let σ := Equiv.prodCongrRight (fun j => (p j).val)
  refine ⟨e.permCongr σ, (mem_class_group _ _).2 ?_⟩
  intro i
  change (e.symm ((e.permCongr σ) i)).1 = (e.symm i).1 ∧
    r (e.symm ((e.permCongr σ) i)).2 (e.symm i).2
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact ⟨rfl, (mem_class_group _ _).1 (p _).property _⟩

private theorem assemble_apply {m : ℕ} {r : Setoid (Fin 3)}
    (p : Fin m → classPreserving r) (j : Fin m) (i : Fin 3) :
    (assemble r p).val (finProdFinEquiv (j, i)) = finProdFinEquiv (j, (p j).val i) := by
  simp [assemble, Equiv.permCongr_apply, Equiv.prodCongrRight_apply]

private def restrictBlocks {m : ℕ} (r : Setoid (Fin 3)) (σ : classPreserving (blockSetoid m r))
    (j : Fin m) : classPreserving r := by
  let e := finProdFinEquiv (m := m) (n := 3)
  let π := e.symm.permCongr σ.val
  have hem (p : Fin m × Fin 3) : (π p).1 = p.1 ∧ r (π p).2 p.2 := by
    have hi := (mem_class_group _ _).1 σ.property (e p)
    change (e.symm (σ.val (e p))).1 = (e.symm (e p)).1 ∧
      r (e.symm (σ.val (e p))).2 (e.symm (e p)).2 at hi
    simpa only [π, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_apply_apply] using hi
  exact ⟨onBlock π (fun p => (hem p).1) j, (mem_class_group _ _).2 fun i => (hem (j, i)).2⟩

private theorem restrict_apply {m : ℕ} {r : Setoid (Fin 3)}
    (σ : classPreserving (blockSetoid m r)) (j : Fin m) (i : Fin 3) :
    (restrictBlocks r σ j).val i = (finProdFinEquiv.symm (σ.val (finProdFinEquiv (j, i)))).2 :=
  rfl

private def blockPermutations (m : ℕ) (r : Setoid (Fin 3)) :
    (Fin m → classPreserving r) ≃ classPreserving (blockSetoid m r) where
  toFun := assemble r
  invFun := restrictBlocks r
  left_inv p := by
    funext j
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rw [restrict_apply, assemble_apply, Equiv.symm_apply_apply]
  right_inv σ := by
    let e := finProdFinEquiv (m := m) (n := 3)
    apply Subtype.ext
    apply Equiv.ext
    intro k
    obtain ⟨⟨j, i⟩, rfl⟩ := e.surjective k
    change (assemble r (restrictBlocks r σ)).val (finProdFinEquiv (j, i)) =
      σ.val (finProdFinEquiv (j, i))
    apply (finProdFinEquiv (m := m) (n := 3)).symm.injective
    rw [assemble_apply, Equiv.symm_apply_apply, restrict_apply]
    apply Prod.ext
    swap
    · rfl
    have h := (mem_class_group _ _).1 σ.property (e (j, i))
    change (e.symm (σ.val (e (j, i)))).1 = (e.symm (e (j, i))).1 ∧ _ at h
    simpa only [Equiv.symm_apply_apply] using h.1.symm

/-- Each factor uses two columns from the same block. -/
private theorem repeated_crossSum (m : ℕ) (r s : Setoid (Fin 3)) :
    crossSum (classPreserving (blockSetoid m r)) (classPreserving (blockSetoid m s))
      (repeatedGram m) =
    (crossSum (classPreserving r) (classPreserving s) (seedVectorsᴴ * seedVectors)) ^ m := by
  classical
  let A := seedVectorsᴴ * seedVectors
  let e := finProdFinEquiv (m := m) (n := 3)
  unfold crossSum
  have hprod (p : Fin m → classPreserving r) (q : Fin m → classPreserving s) :
      (∏ k, repeatedGram m ((assemble r p).val k) ((assemble s q).val k)) =
        ∏ j, ∏ i, A ((p j).val i) ((q j).val i) := by
    rw [← e.prod_comp (fun k => repeatedGram m ((assemble r p).val k) ((assemble s q).val k)),
      Fintype.prod_prod_type]
    simp only [A, e, assemble_apply, repeatedGram_apply]
  calc
    _ = ∑ p : Fin m → classPreserving r, ∑ q : Fin m → classPreserving s,
        ∏ j, ∏ i, A ((p j).val i) ((q j).val i) := by
      rw [← (blockPermutations m r).sum_comp]
      refine sum_congr rfl fun p _ => ?_
      rw [← (blockPermutations m s).sum_comp]
      exact sum_congr rfl fun q _ => hprod p q
    _ = ∑ p : Fin m → classPreserving r,
        ∏ j, ∑ τ : classPreserving s, ∏ i, A ((p j).val i) (τ.val i) :=
      sum_congr rfl fun p _ =>
        (Fintype.prod_sum (fun j (τ : classPreserving s) =>
          ∏ i, A ((p j).val i) (τ.val i))).symm
    _ = ∏ _ : Fin m, ∑ σ : classPreserving r, ∑ τ : classPreserving s,
        ∏ i, A (σ.val i) (τ.val i) :=
      (Fintype.prod_sum (fun _ (σ : classPreserving r) =>
        ∑ τ : classPreserving s, ∏ i, A (σ.val i) (τ.val i))).symm
    _ = _ := by simp only [A, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def singletonClass (k : Fin 3) : Setoid (Fin 3) :=
  Setoid.ker (fun i : Fin 3 => i == k)

private noncomputable def seedDescription (k : Fin 3) (swap : Equiv.Perm (Fin 3))
    (hfix : ∀ i, singletonClass k (swap i) i)
    (hall : ∀ σ : Equiv.Perm (Fin 3), (∀ i, singletonClass k (σ i) i) →
      σ = 1 ∨ σ = swap) (hswap : swap ≠ 1) :
    Bool ≃ classPreserving (singletonClass k) := by
  let e (b : Bool) : classPreserving (singletonClass k) :=
    ⟨if b then swap else 1, (mem_class_group _ _).2 (by
      cases b
      · exact fun i => (singletonClass k).refl i
      · exact hfix)⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro b c h
    cases b <;> cases c <;> try rfl
    · exact (hswap (congrArg Subtype.val h).symm).elim
    · exact (hswap (congrArg Subtype.val h)).elim
  · intro σ
    rcases hall σ.val ((mem_class_group _ _).1 σ.property) with h | h
    · exact ⟨false, Subtype.ext h.symm⟩
    · exact ⟨true, Subtype.ext h.symm⟩

private theorem seed_total :
    crossSum (classPreserving (singletonClass 2)) (classPreserving (singletonClass 0))
      (seedVectorsᴴ * seedVectors) = 9 - Complex.I := by
  classical
  have hfixL : ∀ i : Fin 3, (Equiv.swap 0 1 i == 2) = (i == 2) := by decide
  have hfixR : ∀ i : Fin 3, (Equiv.swap 1 2 i == 0) = (i == 0) := by decide
  have hL : ∀ σ : Equiv.Perm (Fin 3), (∀ i, (σ i == 2) = (i == 2)) →
      σ = 1 ∨ σ = Equiv.swap 0 1 := by decide +kernel
  have hR : ∀ σ : Equiv.Perm (Fin 3), (∀ i, (σ i == 0) = (i == 0)) →
      σ = 1 ∨ σ = Equiv.swap 1 2 := by decide +kernel
  let e := seedDescription 2 (Equiv.swap 0 1) hfixL hL (by decide)
  let f := seedDescription 0 (Equiv.swap 1 2) hfixR hR (by decide)
  unfold crossSum
  rw [← e.sum_comp]
  simp_rw [← f.sum_comp]
  change (∑ b : Bool, ∑ c : Bool, ∏ i, (seedVectorsᴴ * seedVectors)
      ((if b then Equiv.swap 0 1 else 1) i) ((if c then Equiv.swap 1 2 else 1) i)) = _
  norm_num [seedVectors, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
    Fin.prod_univ_succ, Fintype.sum_bool, Equiv.swap_apply_def]
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

private theorem negative_real_total : ((9 - Complex.I) ^ 15).re < 0 := by
  have h : (9 - Complex.I) ^ 15 = -20078071648128 - 224842906547072 * Complex.I := by
    norm_num [Complex.ext_iff, pow_succ, Complex.mul_re, Complex.mul_im]
  rw [h]
  norm_num [Complex.mul_re]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro H
  obtain ⟨c, hc, hbound⟩ := H 45 (blockSetoid 15 (singletonClass 2))
    (blockSetoid 15 (singletonClass 0))
  have hpsd := repeatedGram_psd 15
  have hb := hbound (repeatedGram 15) hpsd.isHermitian hpsd (repeatedGram_rank 15 (by decide))
  have hb' :
      c * (4 : ℝ)^15 ≤ ((9 - Complex.I)^15).re := by
    calc
      _ = c * (∏ i : Fin (15 * 3), ((repeatedGram 15) i i).re) := by
        rw [repeatedGram_diagonal 15]
      _ ≤ _ := hb.trans_eq (congrArg Complex.re (by
        rw [repeated_crossSum 15 (singletonClass 2) (singletonClass 0), seed_total]))
  exact (not_lt_of_ge (le_trans (mul_nonneg hc.le (by positivity)) hb')) negative_real_total
