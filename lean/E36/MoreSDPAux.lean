module

public import E36.MoreDiamond

/-!
# E36, more: helpers for the semidefinite program

Spectral facts: a Hermitian `F` with `-1 ≤ F ≤ 1` is a contraction (conjugate by the eigenvector
unitary: the eigenvalues lie in `[-1, 1]`), and a positive definite `τ` factors as `R Rᴴ` with `R`
invertible (`R = V diag(√λ)`). Identities for `Φ ⊗ id`: it commutes with multiplication by `1 ⊗ X`
on the left and `1 ⊗ Y` on the right when `Φ` is linear (`tensorId_kron_mul`), and
`(1 ⊗ Rᴴ) Ω (1 ⊗ R)` is the projector on the vector `(h, r) ↦ conj R(h, r)` (`kron_omega_kron`).
Finally `Q_{U,U}`, hence `Q_{U,U} ⊗ id` and the Choi matrix, preserve Hermiticity, so the
objective `Tr(J W)` is real on Hermitian `W`.
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Hermitian `F` with `1 - F ≥ 0` and `1 + F ≥ 0` is a contraction. -/
theorem isContraction_of_hermitian {F : Matrix n n ℂ} (hF : F.IsHermitian)
    (h1 : (1 - F).PosSemidef) (h2 : (1 + F).PosSemidef) : IsContraction F := by
  set V : Matrix n n ℂ := hF.eigenvectorUnitary.1 with hVdef
  have hV1 : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hF.eigenvectorUnitary.2
  have hV2 : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hF.eigenvectorUnitary.2
  set d : n → ℝ := hF.eigenvalues with hd
  have hFe : F = V * diagonal (fun i => (d i : ℂ)) * Vᴴ := hermitian_eq_mul hF
  have hconj : ∀ G : Matrix n n ℂ, Vᴴ * (V * G * Vᴴ) * V = G := fun G => by
    rw [show Vᴴ * (V * G * Vᴴ) * V = (Vᴴ * V) * G * (Vᴴ * V) by simp only [Matrix.mul_assoc],
      hV2, Matrix.one_mul, Matrix.mul_one]
  have e1 : Vᴴ * (1 - F) * V = diagonal (fun i => ((1 - d i : ℝ) : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV2, hFe, hconj, ← diagonal_one,
      diagonal_sub]
    congr 1
    funext i
    push_cast
    ring
  have e2 : Vᴴ * (1 + F) * V = diagonal (fun i => ((1 + d i : ℝ) : ℂ)) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV2, hFe, hconj, ← diagonal_one,
      diagonal_add]
    congr 1
    funext i
    push_cast
    ring
  have p1 := h1.conjTranspose_mul_mul_same V
  have p2 := h2.conjTranspose_mul_mul_same V
  rw [e1, posSemidef_diagonal_iff] at p1
  rw [e2, posSemidef_diagonal_iff] at p2
  have hb : ∀ i, 0 ≤ 1 - d i ^ 2 := fun i => by
    have q1 := Complex.zero_le_real.1 (p1 i)
    have q2 := Complex.zero_le_real.1 (p2 i)
    nlinarith
  have e3 : 1 - Fᴴ * F = V * diagonal (fun i => ((1 - d i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
    have hD : diagonal (fun i => ((1 - d i ^ 2 : ℝ) : ℂ)) =
        1 - diagonal (fun i => (d i : ℂ)) * diagonal (fun i => (d i : ℂ)) := by
      rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_sub]
      congr 1
      funext i
      push_cast
      ring
    rw [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV1, hF.eq, hFe]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV2, Matrix.one_mul]
  unfold IsContraction
  rw [e3]
  exact (posSemidef_diagonal_iff.2 fun i =>
    Complex.zero_le_real.2 (hb i)).mul_mul_conjTranspose_same V

/-- A positive definite matrix is `R Rᴴ` with `R` invertible. -/
theorem exists_factor_of_posDef {τ : Matrix n n ℂ} (hτ : τ.PosDef) :
    ∃ R Rinv : Matrix n n ℂ, R * Rᴴ = τ ∧ R * Rinv = 1 ∧ Rinv * R = 1 := by
  have hH := hτ.isHermitian
  set V : Matrix n n ℂ := hH.eigenvectorUnitary.1 with hVdef
  have hV1 : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
  have hV2 : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  have hpos : ∀ i, 0 < hH.eigenvalues i := hτ.eigenvalues_pos
  have hs : ∀ i, (√(hH.eigenvalues i) : ℂ) ≠ 0 := fun i => by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 (hpos i)).ne'
  refine ⟨V * diagonal (fun i => (√(hH.eigenvalues i) : ℂ)),
    diagonal (fun i => ((√(hH.eigenvalues i) : ℂ))⁻¹) * Vᴴ, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, diagonal_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal, ← Matrix.mul_assoc]
    conv_rhs => rw [hermitian_eq_mul hH]
    congr 3
    funext i
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hpos i).le]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    rw [show (fun i => (√(hH.eigenvalues i) : ℂ) * (√(hH.eigenvalues i) : ℂ)⁻¹) = fun _ => 1 from
      funext fun i => mul_inv_cancel₀ (hs i), diagonal_one, Matrix.one_mul, hV1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV2, Matrix.one_mul, diagonal_mul_diagonal]
    rw [show (fun i => (√(hH.eigenvalues i) : ℂ)⁻¹ * (√(hH.eigenvalues i) : ℂ)) = fun _ => 1 from
      funext fun i => inv_mul_cancel₀ (hs i), diagonal_one]

omit [DecidableEq n] in
/-- For Hermitian `M` and `W`, `Tr(M W)` is real. -/
theorem trace_mul_im_eq_zero {M W : Matrix n n ℂ} (hM : M.IsHermitian) (hW : W.IsHermitian) :
    (M * W).trace.im = 0 := by
  have h : star (M * W).trace = (M * W).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hM.eq, hW.eq, trace_mul_comm]
  exact Complex.conj_eq_iff_im.1 h

end Spectral

/-! ### `Φ ⊗ id` and `Ω` -/

/-- `Φ ⊗ id` commutes with `1 ⊗ X` on the left and `1 ⊗ Y` on the right, for linear `Φ`. -/
theorem tensorId_kron_mul {N R : Type*} [Fintype N] [Fintype R] [DecidableEq N]
    (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (X Y : Matrix R R ℂ) (Z : Matrix (N × R) (N × R) ℂ) :
    tensorId Φ R (((1 : Matrix N N ℂ) ⊗ₖ X) * Z * ((1 : Matrix N N ℂ) ⊗ₖ Y)) =
      ((1 : Matrix N N ℂ) ⊗ₖ X) * tensorId Φ R Z * ((1 : Matrix N N ℂ) ⊗ₖ Y) := by
  have hblk : ∀ i j : R, (Matrix.of fun u v =>
      (((1 : Matrix N N ℂ) ⊗ₖ X) * Z * ((1 : Matrix N N ℂ) ⊗ₖ Y)) (u, i) (v, j)) =
      ∑ k, ∑ l, (X i k * Y l j) • (Matrix.of fun u v => Z (u, k) (v, l)) := by
    intro i j
    ext u v
    simp only [of_apply, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext ⟨h, i⟩ ⟨h', j⟩
  simp only [tensorId, of_apply]
  rw [hblk]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, one_mul,
    zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `Ω` is the projector on the unnormalized maximally entangled vector. -/
theorem omegaOp_eq (H : Type*) [DecidableEq H] :
    omegaOp H = vecMulVec (fun p : H × H => if p.1 = p.2 then (1 : ℂ) else 0)
      (star fun p : H × H => if p.1 = p.2 then (1 : ℂ) else 0) := by
  ext p q
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;>
    simp [omegaOp, vecMulVec_apply, h1, h2]

/-- `(1 ⊗ Rᴴ)` maps the maximally entangled vector to `(h, r) ↦ conj R(h, r)`. -/
theorem kron_conjTranspose_mulVec_omega {H : Type*} [Fintype H] [DecidableEq H]
    (R : Matrix H H ℂ) :
    ((1 : Matrix H H ℂ) ⊗ₖ Rᴴ) *ᵥ (fun p : H × H => if p.1 = p.2 then (1 : ℂ) else 0) =
      fun p => star (R p.1 p.2) := by
  funext p
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    conjTranspose_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `(1 ⊗ Rᴴ) Ω (1 ⊗ R)` is the projector on `ψ(h, r) = conj R(h, r)`. -/
theorem kron_omega_kron {H : Type*} [Fintype H] [DecidableEq H] (R : Matrix H H ℂ) :
    ((1 : Matrix H H ℂ) ⊗ₖ Rᴴ) * omegaOp H * ((1 : Matrix H H ℂ) ⊗ₖ R) =
      vecMulVec (fun p => star (R p.1 p.2)) (star fun p => star (R p.1 p.2)) := by
  rw [omegaOp_eq, mul_vecMulVec, vecMulVec_mul, kron_conjTranspose_mulVec_omega]
  congr 1
  rw [← kron_conjTranspose_mulVec_omega R, star_mulVec, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_conjTranspose]

/-- `(1 ⊗ R)ᴴ = 1 ⊗ Rᴴ`. -/
theorem one_kron_conjTranspose {H R : Type*} [DecidableEq H] (X : Matrix R R ℂ) :
    ((1 : Matrix H H ℂ) ⊗ₖ X)ᴴ = (1 : Matrix H H ℂ) ⊗ₖ Xᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one]

/-- `(1 ⊗ X)(1 ⊗ Y) = 1 ⊗ XY`. -/
theorem one_kron_mul_one_kron {H R : Type*} [Fintype H] [Fintype R] [DecidableEq H]
    (X Y : Matrix R R ℂ) :
    ((1 : Matrix H H ℂ) ⊗ₖ X) * ((1 : Matrix H H ℂ) ⊗ₖ Y) = (1 : Matrix H H ℂ) ⊗ₖ (X * Y) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-! ### Hermiticity -/

/-- `Q_{U,U}` preserves adjoints. -/
theorem qMap_conjTranspose {A B : Type*} [Fintype A] [Fintype B] (U : Matrix (A × B) (A × B) ℂ)
    (Z : Matrix (A × B) (A × B) ℂ) : qMap U U Zᴴ = (qMap U U Z)ᴴ := by
  change partialTranspose (U * partialTranspose Zᴴ * Uᴴ) =
    (partialTranspose (U * partialTranspose Z * Uᴴ))ᴴ
  rw [partialTranspose_conjTranspose Z,
    ← partialTranspose_conjTranspose (U * partialTranspose Z * Uᴴ)]
  congr 1
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- `Φ ⊗ id` preserves adjoints when `Φ` does. -/
theorem tensorId_conjTranspose {N R : Type*} (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (hΦ : ∀ M, Φ Mᴴ = (Φ M)ᴴ) (Z : Matrix (N × R) (N × R) ℂ) :
    (tensorId Φ R Z)ᴴ = tensorId Φ R Zᴴ := by
  ext p q
  have hb : (Matrix.of fun h h' => Zᴴ (h, p.2) (h', q.2)) =
      (Matrix.of fun h h' => Z (h, q.2) (h', p.2))ᴴ := by
    ext u v
    rfl
  rw [conjTranspose_apply]
  simp only [tensorId, of_apply]
  rw [hb, hΦ, conjTranspose_apply]

/-- `Ω` is Hermitian. -/
theorem omegaOp_isHermitian (H : Type*) [DecidableEq H] : (omegaOp H).IsHermitian := by
  ext p q
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [omegaOp, h1, h2]

/-- The Choi matrix of `Q_{U,U}` is Hermitian. -/
theorem choi_isHermitian {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) : (choi (qMap U U)).IsHermitian := by
  unfold choi
  change (tensorId (qMap U U) (A × B) (omegaOp (A × B)))ᴴ = _
  rw [tensorId_conjTranspose _ (qMap_conjTranspose U), (omegaOp_isHermitian _).eq]

end E36
