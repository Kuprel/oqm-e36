module

public import E36.TraceNorm

/-!
# E36, pure inputs: a bound on product vectors is a bound on all vectors

A vector on `X × Y` is described by its coefficient matrix `M : Matrix X Y ℂ`. The partial
transpose of the projector `|M⟩⟨M|` has trace norm `‖M‖₁²`, so for pure states the logarithmic
negativity is `2 log₂ ‖M‖₁`.

`gate U M` is the coefficient matrix of `(U ⊗ 1) |M⟩`. If `κ` bounds `‖gate U (a ⊗ b)‖₁` for all
unit vectors `a`, `b` and all finite ancillas (`ProductBound U κ`), then the Schmidt form of `M`
gives `‖gate U M‖₁ ≤ κ ‖M‖₁` for every `M`. Two such bounds are used later: the sum of the absolute
values of the entries of `U`, and `2 ^ (c / 2)` for any upper bound `c` of the separable values.
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

/-! ### The partial transpose of a pure state -/

/-- The projector on the vector with coefficient matrix `M`. -/
def pureState {X Y : Type*} (M : Matrix X Y ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun p q => M p.1 p.2 * star (M q.1 q.2)

/-- Up to the order of the columns, the partial transpose of `|M⟩⟨M|` is `M ⊗ Mᴴ`. -/
theorem partialTranspose_pureState {X Y : Type*} (M : Matrix X Y ℂ) :
    partialTranspose (pureState M) =
      (M ⊗ₖ Mᴴ).submatrix (Equiv.refl (X × Y)) (Equiv.prodComm X Y) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rfl

/-- The partial transpose of `|M⟩⟨M|` has trace norm `‖M‖₁²`. -/
theorem traceNorm_partialTranspose_pureState {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (M : Matrix X Y ℂ) :
    traceNorm (partialTranspose (pureState M)) = traceNorm M ^ 2 := by
  rw [partialTranspose_pureState, traceNorm_submatrix_equiv, traceNorm_kronecker,
    traceNorm_conjTranspose, sq]

/-- The logarithmic negativity of a pure state is `2 log₂ ‖M‖₁`. -/
theorem logNegativity_pureState {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (M : Matrix X Y ℂ) :
    logNegativity (pureState M) = 2 * Real.logb 2 (traceNorm M) := by
  rw [logNegativity, traceNorm_partialTranspose_pureState, Real.logb_pow, Nat.cast_ofNat]

/-! ### The gate acting on coefficient matrices -/

/-- The coefficient matrix of `(U ⊗ 1) |M⟩`, where `U` acts on `A × B` and `E`, `F` are ancillas. -/
def gate {A B E F : Type*} [Fintype A] [Fintype B] (U : Matrix (A × B) (A × B) ℂ)
    (M : Matrix (A × E) (B × F) ℂ) : Matrix (A × E) (B × F) ℂ :=
  Matrix.of fun x y => ∑ p : A × B, U (x.1, y.1) p * M (p.1, x.2) (p.2, y.2)

/-- `U ⊗ 1` applied to a vector, with the sum over the ancilla indices carried out. -/
theorem withAncillas_mulVec {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] (U : Matrix (A × B) (A × B) ℂ)
    (v : (A × A') × (B × B') → ℂ) (x : A × A') (y : B × B') :
    (withAncillas U A' B' *ᵥ v) (x, y) =
      ∑ p : A × B, U (x.1, y.1) p * v ((p.1, x.2), (p.2, y.2)) := by
  simp only [mulVec, dotProduct, withAncillas, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    ite_and]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single_of_mem x.2 (Finset.mem_univ _) fun a' _ ha' => by simp [ha'.symm]]
  simp

/-- `U ⊗ 1` maps the product vector `a ⊗ b` to the vector with coefficient matrix
`gate U (a bᵀ)`. -/
theorem conj_productState {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] (U : Matrix (A × B) (A × B) ℂ) (a : A × A' → ℂ)
    (b : B × B' → ℂ) :
    withAncillas U A' B' * productState a b * (withAncillas U A' B')ᴴ =
      pureState (gate U (vecMulVec a b)) := by
  have h : productState a b =
      vecMulVec (fun p => a p.1 * b p.2) (star fun p => a p.1 * b p.2) := by
    ext p q
    rfl
  rw [h, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [vecMulVec_apply, Pi.star_apply, withAncillas_mulVec, withAncillas_mulVec]
  rfl

/-- The gate acts linearly on coefficient matrices. -/
theorem gate_sum_smul {A B E F ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    (U : Matrix (A × B) (A × B) ℂ) (s : ι → ℂ) (M : ι → Matrix (A × E) (B × F) ℂ) :
    gate U (∑ k, s k • M k) = ∑ k, s k • gate U (M k) := by
  ext x y
  simp only [gate, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by ring

/-! ### From product vectors to all vectors -/

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- `κ` bounds the trace norm of the coefficient matrix of `(U ⊗ 1)(a ⊗ b)` for all unit vectors
`a`, `b` and all finite ancillas. -/
def ProductBound (U : Matrix (A × B) (A × B) ℂ) (κ : ℝ) : Prop :=
  ∀ (E F : Type) [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    (a : A × E → ℂ) (b : B × F → ℂ), ∑ i, ‖a i‖ ^ 2 = 1 → ∑ j, ‖b j‖ ^ 2 = 1 →
      traceNorm (gate U (vecMulVec a b)) ≤ κ

/-- A bound on product vectors is a bound on all vectors, by the Schmidt form. -/
theorem ProductBound.traceNorm_gate_le {U : Matrix (A × B) (A × B) ℂ} {κ : ℝ}
    (h : ProductBound U κ) {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    (M : Matrix (A × E) (B × F) ℂ) : traceNorm (gate U M) ≤ κ * traceNorm M := by
  rcases isEmpty_or_nonempty (A × E) with h0 | h0
  · rw [Subsingleton.elim (gate U M) 0, Subsingleton.elim M 0, traceNorm_zero, mul_zero]
  · obtain ⟨s, u, v, hs, hu, hv, hM, hsum⟩ := exists_schmidt M
    calc traceNorm (gate U M)
        = traceNorm (∑ k, (s k : ℂ) • gate U (vecMulVec (u k) (v k))) := by
          rw [← gate_sum_smul, ← hM]
      _ ≤ ∑ k, traceNorm ((s k : ℂ) • gate U (vecMulVec (u k) (v k))) := traceNorm_sum_le _ _
      _ = ∑ k, s k * traceNorm (gate U (vecMulVec (u k) (v k))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hs k)]
      _ ≤ ∑ k, s k * κ := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (h E F _ _ (hu k) (hv k)) (hs k)
      _ = κ * traceNorm M := by rw [← Finset.sum_mul, hsum, mul_comm]

/-! ### Two product bounds -/

/-- Cutting a vector down to one value of its first index, and moving it, does not lengthen it. -/
theorem sum_norm_sq_ite_le {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I] (a : I × E → ℂ)
    (i j : I) :
    ∑ x : I × E, ‖(if x.1 = i then a (j, x.2) else 0 : ℂ)‖ ^ 2 ≤ ∑ x, ‖a x‖ ^ 2 := by
  have h1 : ∑ x : I × E, ‖(if x.1 = i then a (j, x.2) else 0 : ℂ)‖ ^ 2 = ∑ e, ‖a (j, e)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      fun i' _ hi' => by simp [hi']]
    simp
  rw [h1, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun j => ∑ e, ‖a (j, e)‖ ^ 2)
    (fun j _ => Finset.sum_nonneg fun e _ => sq_nonneg _) (Finset.mem_univ j)

/-- The sum of the absolute values of the entries of `U` bounds the gate on product vectors,
whatever the ancillas: `U` is a combination of products of local operators that do not lengthen
vectors. -/
theorem productBound_sum_norm (U : Matrix (A × B) (A × B) ℂ) :
    ProductBound U (∑ p, ∑ q, ‖U p q‖) := by
  intro E F _ _ _ _ a b ha hb
  have key : gate U (vecMulVec a b) = ∑ p : A × B, ∑ q : A × B, U p q •
      vecMulVec (fun x : A × E => if x.1 = p.1 then a (q.1, x.2) else 0)
        (fun y : B × F => if y.1 = p.2 then b (q.2, y.2) else 0) := by
    ext ⟨i, e⟩ ⟨k, f⟩
    simp only [gate, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    refine ((Finset.sum_eq_single_of_mem (i, k) (Finset.mem_univ _) ?_).trans ?_).symm
    · rintro ⟨i', k'⟩ - hne
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h1 : i = i'
      · have h2 : k ≠ k' := fun h2 => hne (by rw [h1, h2])
        simp [h2]
      · simp [h1]
    · simp
  rw [key]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [traceNorm_smul, traceNorm_vecMulVec]
  have h1 := Real.sqrt_le_one.2 ((sum_norm_sq_ite_le a p.1 q.1).trans_eq ha)
  have h2 := Real.sqrt_le_one.2 ((sum_norm_sq_ite_le b p.2 q.2).trans_eq hb)
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_of_le_one_left (Real.sqrt_nonneg _) h1).trans h2)

/-- Any upper bound `c` of the separable values gives the product bound `2 ^ (c / 2)`. -/
theorem productBound_of_mem_upperBounds {U : Matrix (A × B) (A × B) ℂ} {c : ℝ}
    (hc : c ∈ upperBounds (separableValues U)) : ProductBound U ((2 : ℝ) ^ (c / 2)) := by
  intro E F _ _ _ _ a b ha hb
  -- relabel the ancillas by `Fin a'` and `Fin b'`
  let e := (Equiv.refl A).prodCongr (Fintype.equivFin E).symm
  let f := (Equiv.refl B).prodCongr (Fintype.equivFin F).symm
  have h1 : traceNorm (gate U (vecMulVec (a ∘ e) (b ∘ f))) = traceNorm (gate U (vecMulVec a b)) :=
    traceNorm_submatrix_equiv (gate U (vecMulVec a b)) e f
  have ha' : ∑ i, ‖(a ∘ e) i‖ ^ 2 = 1 := (Equiv.sum_comp e fun i => ‖a i‖ ^ 2).trans ha
  have hb' : ∑ j, ‖(b ∘ f) j‖ ^ 2 = 1 := (Equiv.sum_comp f fun j => ‖b j‖ ^ 2).trans hb
  have h2 := hc ⟨_, _, productState (a ∘ e) (b ∘ f),
    subset_convexHull ℝ _ ⟨a ∘ e, b ∘ f, ha', hb', rfl⟩, rfl⟩
  rw [conj_productState, logNegativity_pureState, h1] at h2
  rcases (traceNorm_nonneg (gate U (vecMulVec a b))).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [← Real.logb_le_iff_le_rpow one_lt_two h0]
    linarith

end E36
