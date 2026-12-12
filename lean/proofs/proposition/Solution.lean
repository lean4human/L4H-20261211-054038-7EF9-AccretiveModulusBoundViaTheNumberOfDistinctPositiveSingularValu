import Target

open Matrix ComplexOrder WithLp
open scoped MatrixOrder

variable {n : ℕ} {X P : Matrix (Fin n) (Fin n) ℂ}

private noncomputable def positiveBlocks (h : P.IsHermitian) : Finset ℝ :=
  (Finset.univ.filter fun i => h.eigenvalues i ≠ 0).image h.eigenvalues

private lemma index_of_eigenvector (h : P.IsHermitian) {s : ℝ} {v : Fin n → ℂ}
    (hv : v ≠ 0) (he : P *ᵥ v = (s : ℂ) • v) :
    ∃ i, h.eigenvalues i = s := by
  have hs : Module.End.HasEigenvalue P.toLin' (s : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector P.toLin' (s : ℂ) v from
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply, he]), hv⟩)
  have hm := Module.End.HasEigenvalue.mem_spectrum hs
  rw [Matrix.spectrum_toLin', h.spectrum_eq_image_range] at hm
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hm
  change (h.eigenvalues i : ℂ) = (s : ℂ) at hi
  exact ⟨i, Complex.ofReal_injective hi⟩

private lemma basis_eigenvector (h : P.IsHermitian) (i : Fin n) :
    P *ᵥ ⇑(h.eigenvectorBasis i) = (h.eigenvalues i : ℂ) • ⇑(h.eigenvectorBasis i) := by
  rw [h.mulVec_eigenvectorBasis]
  funext j
  rw [Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private lemma count_positiveBlocks (hp : P.PosSemidef) :
    distinctPosSV P = (positiveBlocks hp.isHermitian).card := by
  let h := hp.isHermitian
  unfold distinctPosSV
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext s
  change (0 < s ∧ ∃ v : Fin n → ℂ, v ≠ 0 ∧ P *ᵥ v = (s : ℂ) • v) ↔
    s ∈ positiveBlocks h
  simp only [positiveBlocks, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hs, v, hv, he⟩
    obtain ⟨i, rfl⟩ := index_of_eigenvector h hv he
    exact ⟨i, hs.ne', rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨lt_of_le_of_ne (hp.eigenvalues_nonneg i) (Ne.symm hi),
      ⇑(h.eigenvectorBasis i), (ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero i), ?_⟩
    exact basis_eigenvector h i

private lemma count_le_rank (hm : IsModulus X P) : distinctPosSV P ≤ X.rank := by
  have hr : P.rank = X.rank := by
    calc
      P.rank = (Pᴴ * P).rank := (rank_conjTranspose_mul_self P).symm
      _ = (Xᴴ * X).rank := by rw [hm.1.isHermitian.eq, hm.2]
      _ = X.rank := rank_conjTranspose_mul_self X
  rw [count_positiveBlocks hm.1, ← hr, hm.1.isHermitian.rank_eq_card_non_zero_eigs,
    Fintype.card_subtype]
  exact Finset.card_image_le

-- Collect all coordinates belonging to the same eigenvalue.
private lemma block_decomposition (h : P.IsHermitian) (v : Fin n → ℂ) :
    ∃ w : ℝ → Fin n → ℂ,
      (∀ s, P *ᵥ w s = (s : ℂ) • w s) ∧
      v = w 0 + ∑ s ∈ positiveBlocks h, w s := by
  let b := h.eigenvectorBasis
  let u : Fin n → Fin n → ℂ := fun i => b.repr (toLp 2 v) i • ⇑(b i)
  have hu : ∑ i, u i = v := by
    simpa only [ofLp_sum, ofLp_smul, ofLp_toLp, u] using
      congrArg (ofLp (p := 2)) (b.sum_repr (toLp 2 v))
  have he (i : Fin n) : P *ᵥ u i = (h.eigenvalues i : ℂ) • u i := by
    have hi : P *ᵥ ⇑(b i) = (h.eigenvalues i : ℂ) • ⇑(b i) := basis_eigenvector h i
    dsimp only [u]
    rw [mulVec_smul, hi, smul_comm]
  let w : ℝ → Fin n → ℂ := fun s => ∑ i ∈ Finset.univ.filter (fun i => h.eigenvalues i = s), u i
  refine ⟨w, fun s => ?_, ?_⟩
  · dsimp only [w]
    rw [mulVec_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [he, (Finset.mem_filter.mp hi).2]
  · have h0 : 0 ∉ positiveBlocks h := by
      simp [positiveBlocks]
    have hmem : ∀ i ∈ Finset.univ, h.eigenvalues i ∈ insert 0 (positiveBlocks h) := by
      intro i _
      by_cases hi : h.eigenvalues i = 0
      · exact Finset.mem_insert.mpr (.inl hi)
      · exact Finset.mem_insert.mpr (.inr
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩))
    rw [← Finset.sum_insert h0]
    exact hu.symm.trans (Finset.sum_fiberwise_of_maps_to hmem u).symm

private lemma blocks_orthogonal (h : P.IsHermitian) {s t : ℝ} (hne : s ≠ t)
    {x y : Fin n → ℂ} (hx : P *ᵥ x = (s : ℂ) • x) (hy : P *ᵥ y = (t : ℂ) • y) :
    star x ⬝ᵥ (P *ᵥ y) = 0 := by
  have he : star (P *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (P *ᵥ y) := by
    rw [star_mulVec, h.eq, dotProduct_mulVec]
  rw [hx, hy, star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, smul_eq_mul] at he
  have hz := (mul_eq_mul_right_iff.mp he).resolve_left (Complex.ofReal_injective.ne hne)
  rw [hy, dotProduct_smul, hz, smul_zero]

private lemma form_blocks (h : P.IsHermitian) (S : Finset ℝ) (w : ℝ → Fin n → ℂ)
    (he : ∀ s, P *ᵥ w s = (s : ℂ) • w s) (v : Fin n → ℂ)
    (hv : v = w 0 + ∑ s ∈ S, w s) :
    star v ⬝ᵥ (P *ᵥ v) = ∑ s ∈ S, star (w s) ⬝ᵥ (P *ᵥ w s) := by
  have hz : P *ᵥ w 0 = 0 := by rw [he, Complex.ofReal_zero, zero_smul]
  have hleft : star (w 0) ⬝ᵥ (P *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← h.eq, ← star_mulVec, hz, star_zero, zero_dotProduct]
  calc
    _ = star (w 0 + ∑ s ∈ S, w s) ⬝ᵥ (P *ᵥ v) := by rw [← hv]
    _ = ∑ s ∈ S, star (w s) ⬝ᵥ (P *ᵥ v) := by
      rw [star_add, add_dotProduct, hleft, zero_add, star_sum, sum_dotProduct]
    _ = _ := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hv, mulVec_add, hz, zero_add, mulVec_sum, dotProduct_sum]
      exact Finset.sum_eq_single_of_mem s hs fun t _ ht =>
        blocks_orthogonal h (Ne.symm ht) (he s) (he t)

private lemma euclidean_sq (x : Fin n → ℂ) :
    star x ⬝ᵥ x = (↑(‖toLp 2 x‖ ^ 2) : ℂ) := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K]
  simp

private lemma gram_form (B : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = (↑(‖toLp 2 (B *ᵥ x)‖ ^ 2) : ℂ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star, euclidean_sq]

private lemma modulus_norm (hm : IsModulus X P) (x : Fin n → ℂ) :
    ‖toLp 2 (X *ᵥ x)‖ = ‖toLp 2 (P *ᵥ x)‖ := by
  have he : Xᴴ * X = Pᴴ * P := by rw [hm.1.isHermitian.eq, hm.2]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [← gram_form, ← gram_form, he]

private lemma real_part_form (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    (star x ⬝ᵥ (reMat X *ᵥ x)).re = (star x ⬝ᵥ (X *ᵥ x)).re := by
  have h : star (star x ⬝ᵥ (X *ᵥ x)) = star x ⬝ᵥ (Xᴴ *ᵥ x) := by
    rw [← Matrix.star_dotProduct (X *ᵥ x) x, star_mulVec, dotProduct_mulVec]
  rw [reMat, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, ← h, smul_eq_mul,
    Complex.star_def]
  norm_num [Complex.mul_re]
  ring

private lemma block_bound (hm : IsModulus X P) {s : ℝ} (hs : 0 ≤ s)
    {x : Fin n → ℂ} (hx : P *ᵥ x = (s : ℂ) • x) :
    (star x ⬝ᵥ (reMat X *ᵥ x)).re ≤ (star x ⬝ᵥ (P *ᵥ x)).re := by
  rw [real_part_form]
  calc
    _ ≤ ‖star x ⬝ᵥ (X *ᵥ x)‖ := Complex.re_le_norm _
    _ ≤ ‖toLp 2 x‖ * ‖toLp 2 (X *ᵥ x)‖ := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
      exact norm_inner_le_norm _ _
    _ = _ := by
      rw [modulus_norm hm, hx, toLp_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hs, dotProduct_smul, smul_eq_mul, euclidean_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      ring

private lemma factor_bound (hm : IsModulus X P) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hq : reMat X = Qᴴ * Q) {s : ℝ} (hs : 0 ≤ s) {x : Fin n → ℂ}
    (hx : P *ᵥ x = (s : ℂ) • x) :
    ‖toLp 2 (Q *ᵥ x)‖ ^ 2 ≤ (star x ⬝ᵥ (P *ᵥ x)).re := by
  have hb := block_bound hm hs hx
  rwa [hq, gram_form, Complex.ofReal_re] at hb

private lemma factor_zero (hm : IsModulus X P) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hq : reMat X = Qᴴ * Q) {x : Fin n → ℂ} (hx : P *ᵥ x = ((0 : ℝ) : ℂ) • x) :
    Q *ᵥ x = 0 := by
  have hb := factor_bound hm hq le_rfl hx
  rw [hx, Complex.ofReal_zero, zero_smul, dotProduct_zero, Complex.zero_re] at hb
  have hz := le_antisymm hb (sq_nonneg _)
  exact (toLp_eq_zero 2).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

private lemma pinching_sum (S : Finset ℝ) (w : ℝ → Fin n → ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) (hz : Q *ᵥ w 0 = 0) (v : Fin n → ℂ)
    (hv : v = w 0 + ∑ s ∈ S, w s) :
    ‖toLp 2 (Q *ᵥ v)‖ ^ 2 ≤ (S.card : ℝ) * ∑ s ∈ S, ‖toLp 2 (Q *ᵥ w s)‖ ^ 2 := by
  rw [hv, mulVec_add, hz, zero_add, mulVec_sum, toLp_sum]
  calc
    _ ≤ (∑ s ∈ S, ‖toLp 2 (Q *ᵥ w s)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

private lemma pinching_form (hm : IsModulus X P) (ha : (reMat X).PosSemidef)
    (v : Fin n → ℂ) :
    (star v ⬝ᵥ (reMat X *ᵥ v)).re ≤
      (distinctPosSV P : ℝ) * (star v ⬝ᵥ (P *ᵥ v)).re := by
  obtain ⟨Q, hq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [star_eq_conjTranspose] at hq
  let h := hm.1.isHermitian
  let S := positiveBlocks h
  obtain ⟨w, he, hv⟩ := block_decomposition h v
  have hp (s : ℝ) (hs : s ∈ S) : 0 ≤ s := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact hm.1.eigenvalues_nonneg i
  rw [hq, gram_form, Complex.ofReal_re, count_positiveBlocks hm.1,
    form_blocks h S w he v hv, Complex.re_sum]
  refine (pinching_sum S w Q (factor_zero hm hq (he 0)) v hv).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun s hs => factor_bound hm hq (hp s hs) (he s))
    (Nat.cast_nonneg S.card)

private lemma scaled_psd (hp : P.PosSemidef) (m : ℕ) :
    (((m : ℝ) : ℂ) • P).PosSemidef := by
  apply hp.smul
  exact Complex.nonneg_iff.mpr ⟨Nat.cast_nonneg _, rfl⟩

private lemma pinching_psd (hm : IsModulus X P) (ha : (reMat X).PosSemidef) :
    (((distinctPosSV P : ℝ) : ℂ) • P - reMat X).PosSemidef := by
  have hb := scaled_psd hm.1 (distinctPosSV P)
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hb.isHermitian.sub ha.isHermitian) fun v => ?_
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, Complex.le_def]
  constructor
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact pinching_form hm ha v
  · exact (Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg v)).2.symm.trans
      (Complex.nonneg_iff.mp (hb.dotProduct_mulVec_nonneg v)).2

private lemma scale_difference (hp : P.PosSemidef) {k l : ℕ} (h : k ≤ l) :
    (((l : ℝ) : ℂ) • P - ((k : ℝ) : ℂ) • P).PosSemidef := by
  rw [← sub_smul, ← Complex.ofReal_sub]
  apply hp.smul
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (Nat.cast_le.mpr h), rfl⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n X P ha hm
  exact ⟨ha, pinching_psd hm ha, scale_difference hm.1 (count_le_rank hm),
    scale_difference hm.1 (by simpa only [Fintype.card_fin] using X.rank_le_card_width)⟩
