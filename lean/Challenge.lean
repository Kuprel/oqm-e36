module

public import Mathlib

/-!
# Challenge: resource independence of the log-negativity entangling capacity (OQM E36)

Campbell (arXiv:1007.1445) conjectured that, for every bipartite unitary `U`, prior entanglement
does not raise the entangling capacity of `U` measured by the logarithmic negativity: the capacity
assisted by prior entanglement, `E^D_LN(U)`, equals the capacity from separable inputs, `E_LN(U)`,
where both allow local ancillas of every finite dimension.

The definitions below are copied without change from `E36/Defs.lean`. This file adds the theorem
`E36.resourceIndependence`, stated with `sorry`: the `sorry` marks the statement to be proved and
is not a proof. `Solution.lean` imports the proof in `E36/Main.lean`, and Comparator checks that
the two statements, and the definitions they use, agree. The claimed solution is due to Brambilla
and Perinotti (arXiv:2612.17726v1, Theorem 2).
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace E36

/-- The trace norm `‖M‖₁ = Tr √(Mᴴ M)`: the sum of the singular values of `M`, which are the square
roots of the eigenvalues of `Mᴴ M`. -/
def traceNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i, √((isHermitian_conjTranspose_mul_self M).eigenvalues i)

/-- The partial transpose on the second party: `⟨x, y| ρ^Γ |x', y'⟩ = ⟨x, y'| ρ |x', y⟩`. -/
def partialTranspose {X Y : Type*} (ρ : Matrix (X × Y) (X × Y) ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- The logarithmic negativity `E_LN(ρ) = log₂ ‖ρ^Γ‖₁` across the cut `X : Y`. -/
def logNegativity {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ρ : Matrix (X × Y) (X × Y) ℂ) : ℝ :=
  Real.logb 2 (traceNorm (partialTranspose ρ))

/-- Density operators: positive semidefinite with trace one. -/
def IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The projector on the product vector `a ⊗ b`. -/
def productState {X Y : Type*} (a : X → ℂ) (b : Y → ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun p q => (a p.1 * b p.2) * star (a q.1 * b q.2)

/-- The separable states of `X : Y`: the convex hull of the pure product states. -/
def Separable (X Y : Type*) [Fintype X] [Fintype Y] : Set (Matrix (X × Y) (X × Y) ℂ) :=
  convexHull ℝ {ρ | ∃ (a : X → ℂ) (b : Y → ℂ),
    ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧ ρ = productState a b}

variable {A B : Type*}

/-- `K = U ⊗ I_{A'B'}` for local ancillas `A'` and `B'`, arranged across the cut `AA' : BB'`. -/
def withAncillas (U : Matrix (A × B) (A × B) ℂ) (A' B' : Type*) [DecidableEq A'] [DecidableEq B'] :
    Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ :=
  Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2.2 = q.2.2 then U (p.1.1, p.2.1) (q.1.1, q.2.1) else 0

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The values `E_LN(K σ K†)` over separable inputs `σ` with local ancillas of any finite
dimensions. -/
def separableValues (U : Matrix (A × B) (A × B) ℂ) : Set ℝ :=
  {r | ∃ (a' b' : ℕ) (σ : Matrix ((A × Fin a') × (B × Fin b')) ((A × Fin a') × (B × Fin b')) ℂ),
    σ ∈ Separable (A × Fin a') (B × Fin b') ∧
    r = logNegativity (withAncillas U (Fin a') (Fin b') * σ * (withAncillas U (Fin a') (Fin b'))ᴴ)}

/-- The net gains `E_LN(K ρ K†) - E_LN(ρ)` over all density operators `ρ`, entangled or not, with
local ancillas of any finite dimensions. -/
def assistedGains (U : Matrix (A × B) (A × B) ℂ) : Set ℝ :=
  {r | ∃ (a' b' : ℕ) (ρ : Matrix ((A × Fin a') × (B × Fin b')) ((A × Fin a') × (B × Fin b')) ℂ),
    IsDensity ρ ∧
    r = logNegativity (withAncillas U (Fin a') (Fin b') * ρ * (withAncillas U (Fin a') (Fin b'))ᴴ)
      - logNegativity ρ}

/-- The capacity from separable inputs, `E_LN(U)`. -/
def capacity (U : Matrix (A × B) (A × B) ℂ) : ℝ := sSup (separableValues U)

/-- The capacity assisted by prior entanglement, `E^D_LN(U)`. -/
def assistedCapacity (U : Matrix (A × B) (A × B) ℂ) : ℝ := sSup (assistedGains U)

/-- **OQM E36.** Campbell's conjecture: `E^D_LN(U) = E_LN(U)` for every bipartite unitary `U` of
every finite dimension. Both suprema are over nonempty sets that are bounded above, so they are
suprema in the usual sense. -/
def ResourceIndependence : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB →
    ∀ U ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ,
      ((separableValues U).Nonempty ∧ BddAbove (separableValues U)) ∧
      ((assistedGains U).Nonempty ∧ BddAbove (assistedGains U)) ∧
      assistedCapacity U = capacity U

/-- **OQM E36, resource independence.** For every bipartite unitary of every finite dimension, prior
entanglement does not raise the entangling capacity measured by the logarithmic negativity. The
`sorry` marks the statement to be proved; the proof is `E36.resourceIndependence` in
`E36/Main.lean`, which `Solution.lean` imports. -/
theorem resourceIndependence : ResourceIndependence := by
  sorry

end E36
