module

public import E36.MoreLemma1

/-!
# E36, more: the stabilized distortion `κ₁(U)` is a maximum over product vectors

For `K = U ⊗ 1`, the map `L_K` is `gate U` (`inducedMap_withAncillas`). Local maps `1 ⊗ J` on the
ancillas commute with the gate, so if a product vector is the image of another one under local
contractions that can be undone by contractions, the two give outputs of the same trace norm
(`traceNorm_gate_transfer`). The singular value decomposition of the coefficient matrix of a vector
`a` across `A : E` writes `a = (1 ⊗ W) a₀` and `a₀ = (1 ⊗ Wᴴ) a` with a contraction `W` whose
adjoint is a contraction and `a₀` on `A × A` (`exists_ancilla_factor`): this is the compression of
the ancillas to the local dimensions (the paper's Appendix B). Hence the maximum over unit product
vectors with ancillas `A`, `B`, which exists by compactness, bounds every product vector with every
ancilla (`exists_kappa_optimum`), and `κ₁(U)` equals it (`kappa1_eq`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

/-! ### Local maps on the ancillas -/

/-- `L_K` for `K = U ⊗ 1` is the action of the gate on coefficient matrices. -/
theorem inducedMap_withAncillas {A B E F : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F] (U : Matrix (A × B) (A × B) ℂ)
    (M : Matrix (A × E) (B × F) ℂ) : inducedMap (withAncillas U E F) M = gate U M := by
  ext x y
  exact withAncillas_mulVec U (fun p => M p.1 p.2) x y

/-- `1 ⊗ J` acts on the ancilla index only. -/
theorem kron_one_mulVec {A E E' : Type} [Fintype A] [Fintype E'] [DecidableEq A]
    (J : Matrix E E' ℂ) (v : A × E' → ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ J) *ᵥ v = fun p => ∑ k, J p.2 k * v (p.1, k) := by
  funext p
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- A local map on Alice's ancilla commutes with the gate. -/
theorem gate_kron_mul {A B E E' F : Type} [Fintype A] [Fintype B] [Fintype E'] [DecidableEq A]
    (U : Matrix (A × B) (A × B) ℂ) (J : Matrix E E' ℂ) (M : Matrix (A × E') (B × F) ℂ) :
    gate U (((1 : Matrix A A ℂ) ⊗ₖ J) * M) = ((1 : Matrix A A ℂ) ⊗ₖ J) * gate U M := by
  ext ⟨x, e⟩ ⟨y, f⟩
  simp only [gate, of_apply, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  conv_lhs => enter [2, c]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => by ring

/-- A local map on Bob's ancilla commutes with the gate. -/
theorem gate_mul_kron {A B E F F' : Type} [Fintype A] [Fintype B] [Fintype F'] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) (J : Matrix F F' ℂ) (M : Matrix (A × E) (B × F') ℂ) :
    gate U (M * ((1 : Matrix B B ℂ) ⊗ₖ J)ᵀ) = gate U M * ((1 : Matrix B B ℂ) ⊗ₖ J)ᵀ := by
  ext ⟨x, e⟩ ⟨y, f⟩
  simp only [gate, of_apply, Matrix.mul_apply, transpose_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul, one_mul, zero_mul, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, c]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => by ring

/-- Local maps on the two factors of a product vector. -/
theorem vecMulVec_kron {A B E E' F F' : Type} [Fintype A] [Fintype B] [Fintype E'] [Fintype F']
    [DecidableEq A] [DecidableEq B] (J : Matrix E E' ℂ) (J' : Matrix F F' ℂ) (a : A × E' → ℂ)
    (b : B × F' → ℂ) :
    vecMulVec (((1 : Matrix A A ℂ) ⊗ₖ J) *ᵥ a) (((1 : Matrix B B ℂ) ⊗ₖ J') *ᵥ b) =
      ((1 : Matrix A A ℂ) ⊗ₖ J) * vecMulVec a b * ((1 : Matrix B B ℂ) ⊗ₖ J')ᵀ := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

section Transfer

variable {A B E E' F F' : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype E'] [Fintype F]
  [Fintype F'] [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq E'] [DecidableEq F]
  [DecidableEq F']

omit [Fintype B] [Fintype F] [Fintype F'] [DecidableEq B] [DecidableEq F] [DecidableEq F'] in
/-- The identity on the system tensored with a contraction on the ancilla is a contraction. -/
theorem isContraction_one_kron {J : Matrix E E' ℂ} (hJ : IsContraction J) :
    IsContraction ((1 : Matrix A A ℂ) ⊗ₖ J) :=
  (isContraction_of_mem_unitaryGroup (one_mem _)).kronecker hJ

/-- Local maps on the ancillas that are undone by contractions change neither the norms of the
vectors nor the trace norm of the output of the gate. -/
theorem traceNorm_gate_transfer (U : Matrix (A × B) (A × B) ℂ) {J : Matrix E E' ℂ}
    {J' : Matrix F F' ℂ} (hJ : IsContraction J) (hJh : IsContraction Jᴴ) (hJ' : IsContraction J')
    (hJ'h : IsContraction J'ᴴ) {a : A × E → ℂ} {a₀ : A × E' → ℂ} {b : B × F → ℂ}
    {b₀ : B × F' → ℂ} (ha : a = ((1 : Matrix A A ℂ) ⊗ₖ J) *ᵥ a₀)
    (ha₀ : a₀ = ((1 : Matrix A A ℂ) ⊗ₖ Jᴴ) *ᵥ a) (hb : b = ((1 : Matrix B B ℂ) ⊗ₖ J') *ᵥ b₀)
    (hb₀ : b₀ = ((1 : Matrix B B ℂ) ⊗ₖ J'ᴴ) *ᵥ b) :
    traceNorm (gate U (vecMulVec a b)) = traceNorm (gate U (vecMulVec a₀ b₀)) ∧
      ∑ i, ‖a i‖ ^ 2 = ∑ i, ‖a₀ i‖ ^ 2 ∧ ∑ j, ‖b j‖ ^ 2 = ∑ j, ‖b₀ j‖ ^ 2 := by
  have k1 : IsContraction ((1 : Matrix A A ℂ) ⊗ₖ J) := isContraction_one_kron hJ
  have k2 : IsContraction ((1 : Matrix A A ℂ) ⊗ₖ Jᴴ) := isContraction_one_kron hJh
  have k3 : IsContraction ((1 : Matrix B B ℂ) ⊗ₖ J') :=
    (isContraction_of_mem_unitaryGroup (one_mem _)).kronecker hJ'
  have k4 : IsContraction ((1 : Matrix B B ℂ) ⊗ₖ J'ᴴ) :=
    (isContraction_of_mem_unitaryGroup (one_mem _)).kronecker hJ'h
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · have h1 : gate U (vecMulVec a b) = ((1 : Matrix A A ℂ) ⊗ₖ J) *
        gate U (vecMulVec a₀ b₀) * ((1 : Matrix B B ℂ) ⊗ₖ J')ᵀ := by
      rw [ha, hb, vecMulVec_kron, gate_mul_kron, gate_kron_mul]
    rw [h1]
    exact (traceNorm_mul_contraction_le k3.transpose _).trans (traceNorm_contraction_mul_le k1 _)
  · have h1 : gate U (vecMulVec a₀ b₀) = ((1 : Matrix A A ℂ) ⊗ₖ Jᴴ) *
        gate U (vecMulVec a b) * ((1 : Matrix B B ℂ) ⊗ₖ J'ᴴ)ᵀ := by
      rw [ha₀, hb₀, vecMulVec_kron, gate_mul_kron, gate_kron_mul]
    rw [h1]
    exact (traceNorm_mul_contraction_le k4.transpose _).trans (traceNorm_contraction_mul_le k2 _)
  · rw [ha]
    exact k1.sum_norm_sq_mulVec_le a₀
  · rw [ha₀]
    exact k2.sum_norm_sq_mulVec_le a
  · rw [hb]
    exact k3.sum_norm_sq_mulVec_le b₀
  · rw [hb₀]
    exact k4.sum_norm_sq_mulVec_le b

omit [Fintype B] [Fintype F] [Fintype F'] [DecidableEq B] [DecidableEq F] [DecidableEq F']
  [DecidableEq E'] in
/-- Compression of an ancilla: `a = (1 ⊗ W) a₀` and `a₀ = (1 ⊗ Wᴴ) a`, with `a₀` on `A × A` and
`W`, `Wᴴ` contractions, by the singular value decomposition of the coefficient matrix of `a`. -/
theorem exists_ancilla_factor (a : A × E → ℂ) :
    ∃ (J : Matrix E A ℂ) (a₀ : A × A → ℂ), IsContraction J ∧ IsContraction Jᴴ ∧
      a = ((1 : Matrix A A ℂ) ⊗ₖ J) *ᵥ a₀ ∧ a₀ = ((1 : Matrix A A ℂ) ⊗ₖ Jᴴ) *ᵥ a := by
  obtain ⟨W, V, s, -, -, hWW, hM, -⟩ := exists_svd (Matrix.of fun e x => a (x, e) : Matrix E A ℂ)
  have hJ : IsContraction W := isContraction_of_eq_diagonal hWW
  have hPD : diagonal (fun i => if s i = 0 then (0 : ℂ) else 1) * diagonal (fun i => (s i : ℂ)) =
      diagonal (fun i => (s i : ℂ)) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs with h <;> simp [h]
  have hWN : W * (Wᴴ * (Matrix.of fun e x => a (x, e) : Matrix E A ℂ)) =
      (Matrix.of fun e x => a (x, e) : Matrix E A ℂ) := by
    calc W * (Wᴴ * (Matrix.of fun e x => a (x, e) : Matrix E A ℂ))
        = W * ((Wᴴ * W) * diagonal (fun i => (s i : ℂ)) * Vᴴ) := by
          rw [hM]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, hPD, ← Matrix.mul_assoc, hM]
  refine ⟨W, fun p => (Wᴴ * (Matrix.of fun e x => a (x, e) : Matrix E A ℂ)) p.2 p.1, hJ,
    hJ.conjTranspose, ?_, ?_⟩
  · funext p
    rw [kron_one_mulVec]
    have h1 := congrFun (congrFun hWN p.2) p.1
    rw [Matrix.mul_apply] at h1
    simpa using h1.symm
  · funext p
    rw [kron_one_mulVec]
    simp [Matrix.mul_apply]

/-- Every unit product vector, with any ancillas, has a unit product vector with ancillas `A` and
`B` that gives an output of the same trace norm. -/
theorem exists_compressed (U : Matrix (A × B) (A × B) ℂ) (a : A × E → ℂ) (b : B × F → ℂ)
    (ha : ∑ i, ‖a i‖ ^ 2 = 1) (hb : ∑ j, ‖b j‖ ^ 2 = 1) :
    ∃ (a₀ : A × A → ℂ) (b₀ : B × B → ℂ), ∑ i, ‖a₀ i‖ ^ 2 = 1 ∧ ∑ j, ‖b₀ j‖ ^ 2 = 1 ∧
      traceNorm (gate U (vecMulVec a b)) = traceNorm (gate U (vecMulVec a₀ b₀)) := by
  obtain ⟨J, a₀, hJ, hJh, ha', ha₀⟩ := exists_ancilla_factor a
  obtain ⟨J', b₀, hJ', hJ'h, hb', hb₀⟩ := exists_ancilla_factor b
  obtain ⟨h1, h2, h3⟩ := traceNorm_gate_transfer U hJ hJh hJ' hJ'h ha' ha₀ hb' hb₀
  exact ⟨a₀, b₀, h2.symm.trans ha, h3.symm.trans hb, h1⟩

end Transfer

/-! ### `κ₁` -/

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Relabelling the ancillas does not change the output trace norm. -/
theorem traceNorm_gate_comp_equiv (U : Matrix (A × B) (A × B) ℂ) {E E' F F' : Type} [Fintype E]
    [Fintype E'] [Fintype F] [Fintype F'] [DecidableEq E] [DecidableEq E'] [DecidableEq F]
    [DecidableEq F'] (e : E' ≃ E)
    (f : F' ≃ F) (a : A × E → ℂ) (b : B × F → ℂ) :
    traceNorm (gate U (vecMulVec (a ∘ (Equiv.refl A).prodCongr e)
      (b ∘ (Equiv.refl B).prodCongr f))) = traceNorm (gate U (vecMulVec a b)) :=
  traceNorm_submatrix_equiv (gate U (vecMulVec a b)) ((Equiv.refl A).prodCongr e)
    ((Equiv.refl B).prodCongr f)

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- Relabelling the ancilla does not change the norm of a vector. -/
theorem sum_norm_sq_comp_equiv {E E' : Type} [Fintype E] [Fintype E'] (a : A × E → ℂ)
    (e : E' ≃ E) : ∑ i, ‖(a ∘ (Equiv.refl A).prodCongr e) i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 :=
  Equiv.sum_comp _ fun i => ‖a i‖ ^ 2

/-- The maximum over unit product vectors with ancillas `A` and `B` bounds every unit product
vector with every ancilla. -/
theorem exists_kappa_optimum [Nonempty A] [Nonempty B] (U : Matrix (A × B) (A × B) ℂ) :
    ∃ (a : A × A → ℂ) (b : B × B → ℂ), ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧
      ProductBound U (traceNorm (gate U (vecMulVec a b))) := by
  obtain ⟨a, b, ha, hb, hmax⟩ := exists_optimal_product (withAncillas U A B)
  refine ⟨a, b, ha, hb, fun E F _ _ _ _ a' b' ha' hb' => ?_⟩
  obtain ⟨a₀, b₀, ha₀, hb₀, h⟩ := exists_compressed U a' b' ha' hb'
  rw [h]
  have h1 := hmax a₀ b₀ ha₀ hb₀
  rwa [inducedMap_withAncillas, inducedMap_withAncillas] at h1

/-- A product bound bounds `‖L_K‖₁` for `K = U ⊗ 1`, whatever the ancillas. -/
theorem inducedNuclearNorm_le {U : Matrix (A × B) (A × B) ℂ} {κ : ℝ} (h : ProductBound U κ)
    (hκ : 0 ≤ κ) (E F : Type) [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] :
    inducedNuclearNorm (withAncillas U E F) ≤ κ := by
  refine Real.sSup_le ?_ hκ
  rintro r ⟨M, hM, rfl⟩
  rw [inducedMap_withAncillas, div_le_iff₀ (traceNorm_pos hM)]
  exact h.traceNorm_gate_le M

/-- The value on a unit product vector is at most `‖L_K‖₁`. -/
theorem le_inducedNuclearNorm {U : Matrix (A × B) (A × B) ℂ} {κ : ℝ} (h : ProductBound U κ)
    {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] {a : A × E → ℂ}
    {b : B × F → ℂ} (ha : ∑ i, ‖a i‖ ^ 2 = 1) (hb : ∑ j, ‖b j‖ ^ 2 = 1) :
    traceNorm (gate U (vecMulVec a b)) ≤ inducedNuclearNorm (withAncillas U E F) := by
  refine le_csSup ⟨κ, ?_⟩ ⟨vecMulVec a b, vecMulVec_ne_zero_of_unit ha hb, ?_⟩
  · rintro r ⟨M, hM, rfl⟩
    rw [inducedMap_withAncillas, div_le_iff₀ (traceNorm_pos hM)]
    exact h.traceNorm_gate_le M
  · rw [inducedMap_withAncillas, traceNorm_vecMulVec_unit ha hb, div_one]

/-- `κ₁(U)` is the value of an optimal unit product vector with ancillas `A` and `B`; it is also
`‖L_K‖₁` for these ancillas, and the largest of the `‖L_K‖₁` over ancillas `Fin a'`, `Fin b'`. -/
theorem kappa1_eq [Nonempty A] [Nonempty B] {U : Matrix (A × B) (A × B) ℂ} {a : A × A → ℂ}
    {b : B × B → ℂ} (ha : ∑ i, ‖a i‖ ^ 2 = 1) (hb : ∑ j, ‖b j‖ ^ 2 = 1)
    (h : ProductBound U (traceNorm (gate U (vecMulVec a b)))) :
    kappa1 U = traceNorm (gate U (vecMulVec a b)) ∧
      inducedNuclearNorm (withAncillas U A B) = traceNorm (gate U (vecMulVec a b)) ∧
      IsGreatest (Set.range fun d : ℕ × ℕ =>
        inducedNuclearNorm (withAncillas U (Fin d.1) (Fin d.2))) (kappa1 U) := by
  set κ := traceNorm (gate U (vecMulVec a b)) with hκdef
  have hκ : 0 ≤ κ := traceNorm_nonneg _
  have hbdd : BddAbove (Set.range fun d : ℕ × ℕ =>
      inducedNuclearNorm (withAncillas U (Fin d.1) (Fin d.2))) :=
    ⟨κ, by rintro _ ⟨d, rfl⟩; exact inducedNuclearNorm_le h hκ _ _⟩
  let e := (Fintype.equivFin A).symm
  let f := (Fintype.equivFin B).symm
  have hd : inducedNuclearNorm (withAncillas U (Fin (Fintype.card A)) (Fin (Fintype.card B))) =
      κ := by
    refine le_antisymm (inducedNuclearNorm_le h hκ _ _) ?_
    have h1 := le_inducedNuclearNorm h ((sum_norm_sq_comp_equiv a e).trans ha)
      ((sum_norm_sq_comp_equiv b f).trans hb)
    rwa [traceNorm_gate_comp_equiv] at h1
  have hk : kappa1 U = κ := le_antisymm (ciSup_le fun d => inducedNuclearNorm_le h hκ _ _)
    (le_ciSup_of_le hbdd (Fintype.card A, Fintype.card B) hd.ge)
  refine ⟨hk, le_antisymm (inducedNuclearNorm_le h hκ _ _) (le_inducedNuclearNorm h ha hb), ?_,
    ?_⟩
  · exact ⟨(Fintype.card A, Fintype.card B), hd.trans hk.symm⟩
  · rintro _ ⟨d, rfl⟩
    rw [hk]
    exact inducedNuclearNorm_le h hκ _ _

/-- `κ₁(U)` is attained on a unit product vector with ancillas of the local dimensions. -/
theorem exists_kappa1_attained [Nonempty A] [Nonempty B] (U : Matrix (A × B) (A × B) ℂ) :
    ∃ (a : A × A → ℂ) (b : B × B → ℂ), ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧
      traceNorm (gate U (vecMulVec a b)) = kappa1 U := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_kappa_optimum U
  exact ⟨a, b, ha, hb, (kappa1_eq ha hb h).1.symm⟩

/-- `κ₁(U)` bounds the output trace norm of every unit product vector, whatever the ancillas. -/
theorem productBound_kappa1 [Nonempty A] [Nonempty B] (U : Matrix (A × B) (A × B) ℂ) :
    ProductBound U (kappa1 U) := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_kappa_optimum U
  rw [(kappa1_eq ha hb h).1]
  exact h

/-- `κ₁(U) ≥ 0`. -/
theorem kappa1_nonneg [Nonempty A] [Nonempty B] (U : Matrix (A × B) (A × B) ℂ) :
    0 ≤ kappa1 U := by
  obtain ⟨a, b, -, -, h⟩ := exists_kappa1_attained U
  rw [← h]
  exact traceNorm_nonneg _

/-- Every product bound is at least `κ₁(U)`. -/
theorem kappa1_le_of_productBound [Nonempty A] [Nonempty B] {U : Matrix (A × B) (A × B) ℂ}
    {κ : ℝ} (h : ProductBound U κ) : kappa1 U ≤ κ := by
  obtain ⟨a, b, ha, hb, h1⟩ := exists_kappa1_attained U
  rw [← h1]
  exact h A B a b ha hb

/-- `‖L_K‖₁` with ancillas of the local dimensions is `κ₁(U)`. -/
theorem inducedNuclearNorm_ancillas_eq [Nonempty A] [Nonempty B] (U : Matrix (A × B) (A × B) ℂ) :
    inducedNuclearNorm (withAncillas U A B) = kappa1 U := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_kappa_optimum U
  rw [(kappa1_eq ha hb h).1, (kappa1_eq ha hb h).2.1]

/-- `κ₁(U)` is the largest of the `‖L_K‖₁` over ancillas `Fin a'`, `Fin b'`. -/
theorem isGreatest_kappa1 [Nonempty A] [Nonempty B] (U : Matrix (A × B) (A × B) ℂ) :
    IsGreatest (Set.range fun d : ℕ × ℕ =>
      inducedNuclearNorm (withAncillas U (Fin d.1) (Fin d.2))) (kappa1 U) := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_kappa_optimum U
  exact (kappa1_eq ha hb h).2.2

end E36
