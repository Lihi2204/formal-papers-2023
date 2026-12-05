module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian J. Dukes, Brian Shotwell, "A family
   of repulsive neutral conductor geometries via abstract vector spaces", arXiv:2308.11697 (v1),
   https://arxiv.org/abs/2308.11697v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11697.Electrostatics

/-!
# Point Charge Repulsion and Scale Dependence of Electrostatic Force

This module formalizes Section III.A (`subsec:point-charge`) and Appendix B
(`app:Scale-Dependence-Fz`) of Julian J. Dukes and Brian Shotwell, *"A family of repulsive neutral
conductor geometries via abstract vector spaces"* (`arXiv:2308.11697v1`).

Working directly with a symmetric positive-definite single-layer operator $S : F \to F$ and its
domain-restricted inverse $S^{-1} : \mathrm{Im}(S) \to F$ (`potentialToCharge S hS`), we define the
self-adjoint induced-charge operator
$Q = \frac{S^{-1}|c\rangle\langle c|S^{-1}}{\langle c | S^{-1} | c \rangle} - S^{-1}$ on the
subspace `validPotentials S`, prove its orthogonal-projection identity, negative semi-definiteness,
and null-space characterization ($\ker Q = \mathbb{R}|c\rangle$), establish the point-charge
repulsion theorem ($F_z = \langle d | Q | m \rangle > 0$ under $k_1 |m\rangle + k_2 |d\rangle =
k_3 |c\rangle$ with $k_1, k_2 > 0$ and $|m\rangle \notin \mathbb{R}|c\rangle$), formalize the
nondimensionalized and single-parameter rescaled surface family $\Omega(k, R)$ together with its
unique radial profile $r(\theta)$, boundedness ($r \le R$ with unique maximum at the apex),
hemispherical-bowl limit $k \to 1^-$, and non-constancy of $m$, and derive the exact $R^{-2}$ scale
dependence of $F_z$ from the dilation scaling of the surface measure and operator $S$.

## Main declarations

- `Papers.arxiv_2308_11697.inducedChargeOp`: the domain-restricted linear operator
  $Q : \mathrm{Im}(S) \to F$ (`Q-def`).
- `Papers.arxiv_2308_11697.inner_inducedChargeOp_comm`: self-adjointness (symmetry) of $Q$.
- `Papers.arxiv_2308_11697.inner_inducedChargeOp_self_nonpos`: negative semi-definiteness
  $\langle x | Q | x \rangle \le 0$ for all $x \in \mathrm{Im}(S)$.
- `Papers.arxiv_2308_11697.inner_inducedChargeOp_self_eq_zero_iff`:
  $\langle x | Q | x \rangle = 0$ if and only if $x$ lies in the span of $c$.
- `Papers.arxiv_2308_11697.ker_inducedChargeOp`: $\ker Q = \mathrm{span}_{\mathbb{R}} \{c\}$.
- `Papers.arxiv_2308_11697.pointChargeForceZ`: $z$-component of the force
  $F_z = \langle d | Q | m \rangle$ on a unit point charge at the origin (`Fz-def`).
- `Papers.arxiv_2308_11697.pointChargeForceZ_eq_of_constraint`:
  $F_z = -\frac{k_1}{k_2}\langle m | Q | m \rangle$ (`Force-Fz-is-positive`).
- `Papers.arxiv_2308_11697.pointChargeForceZ_pos`: strict point-charge repulsion $F_z > 0$ under
  the linear constraint (`subsec:point-charge`).
- `Papers.arxiv_2308_11697.pointChargeSurface`: the rescaled point-charge repulsive surface
  family in $\mathbb{R}^3$ (`constraint-rescaled`).
- `Papers.arxiv_2308_11697.pointChargeRadius`: explicit positive radial solution $r(\theta)$ of
  the rescaled point-charge surface equation.
- `Papers.arxiv_2308_11697.potentialToCharge_dilate` and
  `Papers.arxiv_2308_11697.inducedChargeOp_dilate`: exact $S^{-1} = R^{-1} S_0^{-1}$ and
  $Q = R^{-1} Q_0$ dilation scaling laws (`Conductor-Repulsion.tex:339`).
- `Papers.arxiv_2308_11697.pointChargeForceZ_scale_dependence`: derived $R^{-2}$ force scaling
  law of Appendix B (`scale-independent-force`).

## Source correspondence

- `Fz-def` / `Q-def` (`Conductor-Repulsion.tex:180-189`): `inducedChargeOp`,
  `inner_inducedChargeOp_comm`, `inner_inducedChargeOp_self_eq_neg_proj`,
  `inner_inducedChargeOp_self_nonpos`, `inner_inducedChargeOp_self_eq_zero_iff`,
  `inner_inducedChargeOp_self_neg_iff`, `ker_inducedChargeOp`, `pointChargeForceZ`.
- `constraint` / `mQc=0` / `Force-Fz-is-positive` (`Conductor-Repulsion.tex:192-203`):
  `inducedChargeOp_constraint_eq_zero`, `inner_monopole_inducedChargeOp_constraint_eq_zero`,
  `inner_dipole_inducedChargeOp_constraint_eq_zero`, `pointChargeForceZ_eq_of_constraint`,
  `pointChargeForceZ_eq_dipole_of_constraint`, `pointChargeForceZ_pos`,
  `pointCharge_equilibrium_and_repulsion`.
- `constraint-nondimensional` / `constraint-rescaled` (`Conductor-Repulsion.tex:204-228`):
  `rawPointChargeConstraint_iff_potentials`, `nondimensionalPointChargeConstraint_iff`,
  `nondimensionalPointChargeConstraint_rescale`, `nondimensionalPointChargeConstraint_dilate`,
  `pointChargeSurface`, `pointChargeSurface_eq_image_smul`,
  `pointChargeSurface_satisfies_constraint`, `pointChargeRadius`, `pointChargeRadius_unique_pos`,
  `pointChargeRadius_le_scale`, `tendsto_pointChargeRadius_one`,
  `pointChargeSurface_radius_le_scale`, `pointChargeApex_mem_surface`,
  `pointChargeSurface_monopole_nonconstant`.
- `app:Scale-Dependence-Fz` / `scale-independent-force` (`Conductor-Repulsion.tex:324-344`):
  `neg_pointChargeForceZ_eq_rescaled`, `dilateValidPotential`, `potentialToCharge_dilate`,
  `inducedChargeOp_dilate`, `inner_inducedChargeOp_dilate`, `pointChargeForceZ_scale_dependence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11697

open Filter Topology
open scoped RealInnerProductSpace

/-! ### Section III.A: Operator $Q$, Negative Semi-Definiteness, and Null Space -/

section InducedChargeOperator

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The domain-restricted linear operator
$Q(x) = \frac{\langle c | S^{-1} | x \rangle}{\langle c | S^{-1} | c \rangle} S^{-1}|c\rangle -
S^{-1}|x\rangle$ mapping each physical external potential $x \in \mathrm{Im}(S)$ on an isolated
neutral conductor to the induced surface charge density (`Q-def`, `app:Invertibility`). -/
noncomputable def inducedChargeOp (S : F →ₗ[ℝ] F) (hS : IsPosDef S)
    (c : validPotentials S) : validPotentials S →ₗ[ℝ] F where
  toFun x :=
    (⟪(c : F), potentialToCharge S hS x⟫ / ⟪(c : F), potentialToCharge S hS c⟫) •
      potentialToCharge S hS c - potentialToCharge S hS x
  map_add' x y := by
    simp only [map_add, inner_add_right, add_div, add_smul]
    abel
  map_smul' r x := by
    simp only [map_smul, inner_smul_right, mul_div_assoc, RingHom.id_apply, smul_sub, smul_smul]

@[simp]
lemma inducedChargeOp_apply (S : F →ₗ[ℝ] F) (hS : IsPosDef S) (c x : validPotentials S) :
    inducedChargeOp S hS c x =
      (⟪(c : F), potentialToCharge S hS x⟫ / ⟪(c : F), potentialToCharge S hS c⟫) •
        potentialToCharge S hS c - potentialToCharge S hS x := by rfl

/-- The action of `inducedChargeOp S hS c` on an external potential $m \in \mathrm{Im}(S)$
coincides with `neutralInducedCharge S hS c m` (`Conductor-Repulsion.tex:180-186`). -/
theorem inducedChargeOp_eq_neutralInducedCharge (S : F →ₗ[ℝ] F) (hS : IsPosDef S)
    (c m : validPotentials S) :
    inducedChargeOp S hS c m = neutralInducedCharge S hS c m := by
  rw [inducedChargeOp_apply, neutralInducedCharge_def]

/-- Self-adjointness (symmetry) of $Q$ on physical potentials (`Conductor-Repulsion.tex:184`):
$\langle x | Q | y \rangle = \langle y | Q | x \rangle$. -/
theorem inner_inducedChargeOp_comm {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    (c x y : validPotentials S) :
    ⟪(x : F), inducedChargeOp S hS c y⟫ = ⟪(y : F), inducedChargeOp S hS c x⟫ := by
  simp only [inducedChargeOp_apply, inner_sub_right, inner_smul_right]
  have hxy := inner_potentialToCharge_comm hSymm hS x y
  have hxc := inner_potentialToCharge_comm hSymm hS x c
  have hyc := inner_potentialToCharge_comm hSymm hS y c
  rw [hxy, hxc, hyc]
  ring

/-- Equivalent symmetric bilinear form statement $\langle Q x, y \rangle = \langle x, Q y \rangle$.
-/
theorem inner_inducedChargeOp_left_eq_right {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric)
    (hS : IsPosDef S) (c x y : validPotentials S) :
    ⟪inducedChargeOp S hS c x, (y : F)⟫ = ⟪(x : F), inducedChargeOp S hS c y⟫ := by
  rw [real_inner_comm, inner_inducedChargeOp_comm hSymm hS c y x]

/-- For every physical potential $x \in \mathrm{Im}(S)$, $Q x$ has zero total charge:
$\langle c | Q | x \rangle = 0$. -/
theorem inner_const_inducedChargeOp {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c : validPotentials S} (hc : c ≠ 0) (x : validPotentials S) :
    ⟪(c : F), inducedChargeOp S hS c x⟫ = 0 := by
  rw [inducedChargeOp_eq_neutralInducedCharge]
  exact inner_const_neutralInducedCharge hSymm hS hc x

/-- For every physical potential $x \in \mathrm{Im}(S)$, $Q x$ satisfies the equipotential surface
equation $S(Q x) + x = \kappa c$ with $\kappa = \mathrm{neutralConductorPotential}$. -/
theorem apply_inducedChargeOp (S : F →ₗ[ℝ] F) (hS : IsPosDef S) (c x : validPotentials S) :
    S (inducedChargeOp S hS c x) + (x : F) = neutralConductorPotential S hS c x • (c : F) := by
  rw [inducedChargeOp_eq_neutralInducedCharge]
  exact apply_neutralInducedCharge S hS c x

/-- The constant potential vector $c$ lies in the null space of $Q$: $Q c = 0$. -/
theorem inducedChargeOp_self {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c : validPotentials S} (hc : c ≠ 0) :
    inducedChargeOp S hS c c = 0 := by
  have hc_ne : ⟪(c : F), potentialToCharge S hS c⟫ ≠ 0 :=
    ne_of_gt (potentialToCharge_posDef hSymm hS hc)
  simp [inducedChargeOp_apply, div_self hc_ne]

/-- Every scalar multiple $k c$ of $c$ maps to $0$ under $Q$. -/
theorem inducedChargeOp_smul_self {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c : validPotentials S} (hc : c ≠ 0) (k : ℝ) :
    inducedChargeOp S hS c (k • c) = 0 := by
  rw [map_smul, inducedChargeOp_self hSymm hS hc, smul_zero]

/-- Orthogonal projection identity (`Conductor-Repulsion.tex:188-189`): with respect to the
$S^{-1}$-inner product on $\mathrm{Im}(S)$, $\langle x | Q | x \rangle$ is the negative of the
$S^{-1}$-norm squared of
$x - \frac{\langle c | S^{-1} | x \rangle}{\langle c | S^{-1} | c \rangle} c$. -/
theorem inner_inducedChargeOp_self_eq_neg_proj {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c : validPotentials S} (hc : c ≠ 0) (x : validPotentials S) :
    ⟪(x : F), inducedChargeOp S hS c x⟫ =
      -⟪((x - neutralConductorPotential S hS c x • c : validPotentials S) : F),
        potentialToCharge S hS (x - neutralConductorPotential S hS c x • c)⟫ := by
  set α := neutralConductorPotential S hS c x
  have hc_ne : ⟪(c : F), potentialToCharge S hS c⟫ ≠ 0 :=
    ne_of_gt (potentialToCharge_posDef hSymm hS hc)
  have hα : α * ⟪(c : F), potentialToCharge S hS c⟫ = ⟪(c : F), potentialToCharge S hS x⟫ := by
    dsimp [α]
    rw [neutralConductorPotential_def, div_mul_cancel₀ _ hc_ne]
  have hxc : ⟪(x : F), potentialToCharge S hS c⟫ = ⟪(c : F), potentialToCharge S hS x⟫ :=
    inner_potentialToCharge_comm hSymm hS x c
  simp only [inducedChargeOp_apply, ← neutralConductorPotential_def, Submodule.coe_sub,
    Submodule.coe_smul, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  change α * ⟪(x : F), potentialToCharge S hS c⟫ - ⟪(x : F), potentialToCharge S hS x⟫ =
    -(⟪(x : F), potentialToCharge S hS x⟫ - α * ⟪(c : F), potentialToCharge S hS x⟫ -
      α * (⟪(x : F), potentialToCharge S hS c⟫ - α * ⟪(c : F), potentialToCharge S hS c⟫))
  rw [hxc, ← hα]
  ring

/-- The operator $Q$ is negative semi-definite: $\langle x | Q | x \rangle \le 0$ for all
$x \in \mathrm{Im}(S)$ (`Conductor-Repulsion.tex:188`). -/
theorem inner_inducedChargeOp_self_nonpos {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c : validPotentials S} (hc : c ≠ 0) (x : validPotentials S) :
    ⟪(x : F), inducedChargeOp S hS c x⟫ ≤ 0 := by
  rw [inner_inducedChargeOp_self_eq_neg_proj hSymm hS hc x, neg_nonpos]
  exact inner_potentialToCharge_self_nonneg hSymm hS _

/-- Characterization of the quadratic form zero locus (`Conductor-Repulsion.tex:188-189`):
$\langle x | Q | x \rangle = 0$ if and only if $x = k c$ for some scalar $k \in \mathbb{R}$. -/
theorem inner_inducedChargeOp_self_eq_zero_iff {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c : validPotentials S} (hc : c ≠ 0) (x : validPotentials S) :
    ⟪(x : F), inducedChargeOp S hS c x⟫ = 0 ↔ ∃ k : ℝ, x = k • c := by
  rw [inner_inducedChargeOp_self_eq_neg_proj hSymm hS hc x, neg_eq_zero,
    inner_potentialToCharge_self_eq_zero_iff hSymm hS, sub_eq_zero]
  constructor
  · intro hx
    exact ⟨neutralConductorPotential S hS c x, hx⟩
  · rintro ⟨k, rfl⟩
    have hc_ne : ⟪(c : F), potentialToCharge S hS c⟫ ≠ 0 :=
      ne_of_gt (potentialToCharge_posDef hSymm hS hc)
    rw [neutralConductorPotential_def, map_smul, inner_smul_right,
      mul_div_cancel_right₀ k hc_ne]

/-- Equivalently, $\langle x | Q | x \rangle = 0$ if and only if
$x \in \mathrm{span}_{\mathbb{R}} \{c\}$. -/
theorem inner_inducedChargeOp_self_eq_zero_iff_mem_span {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c : validPotentials S} (hc : c ≠ 0) (x : validPotentials S) :
    ⟪(x : F), inducedChargeOp S hS c x⟫ = 0 ↔
      x ∈ Submodule.span ℝ ({c} : Set (validPotentials S)) := by
  rw [inner_inducedChargeOp_self_eq_zero_iff hSymm hS hc x, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.symm⟩

/-- Strict negativity of $\langle x | Q | x \rangle$: $\langle x | Q | x \rangle < 0$ if and only
if $x$ is not a scalar multiple of $c$ (`Conductor-Repulsion.tex:188-189`, `202`). -/
theorem inner_inducedChargeOp_self_neg_iff {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c : validPotentials S} (hc : c ≠ 0) (x : validPotentials S) :
    ⟪(x : F), inducedChargeOp S hS c x⟫ < 0 ↔ ∀ k : ℝ, x ≠ k • c := by
  have hle := inner_inducedChargeOp_self_nonpos hSymm hS hc x
  have hzero := inner_inducedChargeOp_self_eq_zero_iff hSymm hS hc x
  constructor
  · intro hlt k hk
    have h0 : ⟪(x : F), inducedChargeOp S hS c x⟫ = 0 := hzero.2 ⟨k, hk⟩
    exact ne_of_lt hlt h0
  · intro hne
    refine lt_of_le_of_ne hle ?_
    intro h0
    rcases hzero.1 h0 with ⟨k, hk⟩
    exact hne k hk

/-- The null space (kernel) of $Q$ on $\mathrm{Im}(S)$ is spanned by $|c\rangle$
(`Conductor-Repulsion.tex:188`). -/
theorem ker_inducedChargeOp {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c : validPotentials S} (hc : c ≠ 0) :
    LinearMap.ker (inducedChargeOp S hS c) = Submodule.span ℝ ({c} : Set (validPotentials S)) := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hQx
    have h0 : ⟪(x : F), inducedChargeOp S hS c x⟫ = 0 := by rw [hQx, inner_zero_right]
    rcases (inner_inducedChargeOp_self_eq_zero_iff hSymm hS hc x).1 h0 with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact inducedChargeOp_smul_self hSymm hS hc k

/-! ### Section III.A: Point Charge Force $F_z$ and Repulsion Theorem -/

/-- The $z$-component of the electrostatic force $F_z = \langle d | Q | m \rangle$ exerted by the
induced charge distribution $\sigma = Q m$ on a unit point charge at the origin (`Fz-def`). -/
noncomputable def pointChargeForceZ (S : F →ₗ[ℝ] F) (hS : IsPosDef S)
    (c m d : validPotentials S) : ℝ :=
  ⟪(d : F), inducedChargeOp S hS c m⟫

lemma pointChargeForceZ_def (S : F →ₗ[ℝ] F) (hS : IsPosDef S)
    (c m d : validPotentials S) :
    pointChargeForceZ S hS c m d = ⟪(d : F), inducedChargeOp S hS c m⟫ := by rfl

/-- By self-adjointness of $Q$, $F_z = \langle d | Q | m \rangle = \langle m | Q | d \rangle$. -/
theorem pointChargeForceZ_eq_inner_monopole {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S) (c m d : validPotentials S) :
    pointChargeForceZ S hS c m d = ⟪(m : F), inducedChargeOp S hS c d⟫ := by
  rw [pointChargeForceZ, inner_inducedChargeOp_comm hSymm hS]

/-- Under the surface constraint $k_1 |m\rangle + k_2 |d\rangle = k_3 |c\rangle$ (`constraint`),
$Q(k_1 m + k_2 d) = 0$ (`Conductor-Repulsion.tex:198`). -/
theorem inducedChargeOp_constraint_eq_zero {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric)
    (hS : IsPosDef S) {c m d : validPotentials S} (hc : c ≠ 0) {k₁ k₂ k₃ : ℝ}
    (h_constr : k₁ • m + k₂ • d = k₃ • c) :
    inducedChargeOp S hS c (k₁ • m + k₂ • d) = 0 := by
  rw [h_constr, inducedChargeOp_smul_self hSymm hS hc]

/-- Taking the inner product of $Q(k_1 m + k_2 d) = 0$ with $|m\rangle$ gives
$\langle m | Q | k_1 m + k_2 d \rangle = 0$ (`mQc=0`). -/
theorem inner_monopole_inducedChargeOp_constraint_eq_zero {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S) {c m d : validPotentials S} (hc : c ≠ 0)
    {k₁ k₂ k₃ : ℝ} (h_constr : k₁ • m + k₂ • d = k₃ • c) :
    ⟪(m : F), inducedChargeOp S hS c (k₁ • m + k₂ • d)⟫ = 0 := by
  rw [inducedChargeOp_constraint_eq_zero hSymm hS hc h_constr, inner_zero_right]

/-- Footnote 5 (`Conductor-Repulsion.tex:196`): taking the inner product of
$Q(k_1 m + k_2 d) = 0$ with $|d\rangle$ likewise gives
$\langle d | Q | k_1 m + k_2 d \rangle = 0$. -/
theorem inner_dipole_inducedChargeOp_constraint_eq_zero {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S) {c m d : validPotentials S} (hc : c ≠ 0)
    {k₁ k₂ k₃ : ℝ} (h_constr : k₁ • m + k₂ • d = k₃ • c) :
    ⟪(d : F), inducedChargeOp S hS c (k₁ • m + k₂ • d)⟫ = 0 := by
  rw [inducedChargeOp_constraint_eq_zero hSymm hS hc h_constr, inner_zero_right]

/-- Under $k_1 |m\rangle + k_2 |d\rangle = k_3 |c\rangle$ with $k_2 \neq 0$, the force on the point
charge is $F_z = \langle m | Q | d \rangle = -\frac{k_1}{k_2}\langle m | Q | m \rangle$
(`Force-Fz-is-positive`). -/
theorem pointChargeForceZ_eq_of_constraint {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c m d : validPotentials S} (hc : c ≠ 0) {k₁ k₂ k₃ : ℝ} (hk₂ : k₂ ≠ 0)
    (h_constr : k₁ • m + k₂ • d = k₃ • c) :
    pointChargeForceZ S hS c m d = -(k₁ / k₂) * ⟪(m : F), inducedChargeOp S hS c m⟫ := by
  have h0 := inner_monopole_inducedChargeOp_constraint_eq_zero hSymm hS hc h_constr
  rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right] at h0
  rw [pointChargeForceZ_eq_inner_monopole hSymm hS]
  have h1 : k₂ * ⟪(m : F), inducedChargeOp S hS c d⟫ =
      -k₁ * ⟪(m : F), inducedChargeOp S hS c m⟫ := by
    linarith
  calc
    ⟪(m : F), inducedChargeOp S hS c d⟫
      = (-k₁ * ⟪(m : F), inducedChargeOp S hS c m⟫) / k₂ := by
        rw [eq_div_iff hk₂, mul_comm]
        exact h1
    _ = -(k₁ / k₂) * ⟪(m : F), inducedChargeOp S hS c m⟫ := by ring

/-- Dual expression (`Conductor-Repulsion.tex:329`): under $k_1 |m\rangle + k_2 |d\rangle =
k_3 |c\rangle$ with $k_1 \neq 0$, the force on the point charge is
$F_z = -\frac{k_2}{k_1}\langle d | Q | d \rangle$. -/
theorem pointChargeForceZ_eq_dipole_of_constraint {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c m d : validPotentials S} (hc : c ≠ 0) {k₁ k₂ k₃ : ℝ} (hk₁ : k₁ ≠ 0)
    (h_constr : k₁ • m + k₂ • d = k₃ • c) :
    pointChargeForceZ S hS c m d = -(k₂ / k₁) * ⟪(d : F), inducedChargeOp S hS c d⟫ := by
  have h0 := inner_dipole_inducedChargeOp_constraint_eq_zero hSymm hS hc h_constr
  rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right] at h0
  rw [pointChargeForceZ]
  have h1 : k₁ * ⟪(d : F), inducedChargeOp S hS c m⟫ =
      -k₂ * ⟪(d : F), inducedChargeOp S hS c d⟫ := by
    linarith
  calc
    ⟪(d : F), inducedChargeOp S hS c m⟫
      = (-k₂ * ⟪(d : F), inducedChargeOp S hS c d⟫) / k₁ := by
        rw [eq_div_iff hk₁, mul_comm]
        exact h1
    _ = -(k₂ / k₁) * ⟪(d : F), inducedChargeOp S hS c d⟫ := by ring

/-- Main Point-Charge Repulsion Theorem (`Conductor-Repulsion.tex:192-203`): for any symmetric
positive-definite single-layer operator $S : F \to F$ and physical potentials
$c, m, d \in \mathrm{Im}(S)$, if there exist positive constants $k_1, k_2 > 0$ such that
$k_1 |m\rangle + k_2 |d\rangle = k_3 |c\rangle$ with $c \neq 0$ and $|m\rangle$ not a scalar
multiple of $|c\rangle$, then $F_z = \langle d | Q | m \rangle > 0$ (the neutral isolated conductor
repels the point charge). -/
theorem pointChargeForceZ_pos {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c m d : validPotentials S} (hc : c ≠ 0) {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h_constr : k₁ • m + k₂ • d = k₃ • c)
    (hm_nonconst : ∀ α : ℝ, m ≠ α • c) :
    0 < pointChargeForceZ S hS c m d := by
  rw [pointChargeForceZ_eq_of_constraint hSymm hS hc (ne_of_gt hk₂) h_constr]
  have hmQ : ⟪(m : F), inducedChargeOp S hS c m⟫ < 0 :=
    (inner_inducedChargeOp_self_neg_iff hSymm hS hc m).2 hm_nonconst
  have hk_neg : -(k₁ / k₂) < 0 := neg_neg_of_pos (div_pos hk₁ hk₂)
  exact mul_pos_of_neg_of_neg hk_neg hmQ

/-- End-to-end point-charge equilibrium and repulsion on `validPotentials S`
(`app:Invertibility`, `subsec:point-charge`): the induced charge density $\sigma = Q m \in F$ is
charge-neutral, satisfies the equipotential surface condition $S \sigma + m = \kappa c$, uniquely
minimizes electrostatic potential energy among neutral charge distributions, and exerts a strictly
positive repulsive force $F_z = \langle d, \sigma \rangle > 0$. -/
theorem pointCharge_equilibrium_and_repulsion {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c m d : validPotentials S} (hc : c ≠ 0)
    {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h_constr : k₁ • m + k₂ • d = k₃ • c)
    (hm_nonconst : ∀ α : ℝ, m ≠ α • c) :
    let σ := inducedChargeOp S hS c m
    ⟪(c : F), σ⟫ = 0 ∧
      (∃ κ : ℝ, S σ + (m : F) = κ • (c : F)) ∧
      (∀ τ : F, ⟪(c : F), τ⟫ = 0 → conductorEnergy S (m : F) σ ≤ conductorEnergy S (m : F) τ) ∧
      0 < ⟪(d : F), σ⟫ := by
  refine ⟨inner_const_inducedChargeOp hSymm hS hc m,
    ⟨neutralConductorPotential S hS c m, apply_inducedChargeOp S hS c m⟩, ?_,
    pointChargeForceZ_pos hSymm hS hc hk₁ hk₂ h_constr hm_nonconst⟩
  intro τ hτ
  rw [inducedChargeOp_eq_neutralInducedCharge]
  exact (neutralInducedCharge_is_unique_neutral_minimizer hSymm hS hc hτ).1

end InducedChargeOperator

/-! ### Section III.A: Geometry and Parameterization of Point-Charge Repulsive Surfaces -/

/-- Pointwise form of the point-charge repulsion constraint (`Conductor-Repulsion.tex:206`):
$\frac{k_1}{r} + \frac{k_2 \cos\theta}{r^2} = k_3$. -/
def rawPointChargeConstraint (k₁ k₂ k₃ : ℝ) (r : Vec3) : Prop :=
  k₁ / radius r + k₂ * cosTheta r / radius r ^ 2 = k₃

/-- Equivalence between `rawPointChargeConstraint` and the linear relation
$k_1 m(\vec{r}) + k_2 d(\vec{r}) = k_3 c(\vec{r})$ (`constraint`). -/
theorem rawPointChargeConstraint_iff_potentials (k₁ k₂ k₃ : ℝ) (r : Vec3) :
    rawPointChargeConstraint k₁ k₂ k₃ r ↔
      k₁ * monopolePotential r + k₂ * dipolePotential r = k₃ * constPotential r := by
  simp only [rawPointChargeConstraint, monopolePotential_def, dipolePotential_def,
    constPotential_apply]
  have h : k₁ / radius r + k₂ * cosTheta r / radius r ^ 2 =
      k₁ * (1 / radius r) + k₂ * (cosTheta r / radius r ^ 2) := by ring
  rw [h, mul_one]

/-- Nondimensionalized point-charge constraint (`constraint-nondimensional`):
$k_1' \frac{R}{r} + (k_2')^2 \left(\frac{R}{r}\right)^2 \cos\theta = 1$. -/
def nondimensionalPointChargeConstraint (k₁' k₂' R : ℝ) (r : Vec3) : Prop :=
  k₁' * (R / radius r) + k₂' ^ 2 * (R / radius r) ^ 2 * cosTheta r = 1

/-- Equivalence between the raw constraint $\frac{k_1}{r} + \frac{k_2 \cos\theta}{r^2} = k_3$ and
the nondimensional constraint with $k_1' = k_1 / (k_3 R)$ and $k_2' = \sqrt{k_2 / (k_3 R^2)}$
for $k_2 \ge 0$, $k_3 > 0$, $R > 0$ (`Conductor-Repulsion.tex:208-212`). -/
theorem nondimensionalPointChargeConstraint_iff {k₁ k₂ k₃ R : ℝ}
    (hk₂ : 0 ≤ k₂) (hk₃ : 0 < k₃) (hR : 0 < R) (r : Vec3) :
    nondimensionalPointChargeConstraint
        (k₁ / (k₃ * R)) (Real.sqrt (k₂ / (k₃ * R ^ 2))) R r ↔
      rawPointChargeConstraint k₁ k₂ k₃ r := by
  have hk₃_ne : k₃ ≠ 0 := ne_of_gt hk₃
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hsq : Real.sqrt (k₂ / (k₃ * R ^ 2)) ^ 2 = k₂ / (k₃ * R ^ 2) :=
    Real.sq_sqrt (by positivity)
  rw [nondimensionalPointChargeConstraint, rawPointChargeConstraint, hsq]
  have h_ident :
      (k₁ / (k₃ * R)) * (R / radius r) +
          (k₂ / (k₃ * R ^ 2)) * (R / radius r) ^ 2 * cosTheta r =
        (k₁ / radius r + k₂ * cosTheta r / radius r ^ 2) / k₃ := by
    field_simp
  rw [h_ident, div_eq_one_iff_eq hk₃_ne]

/-- Algebraic scale invariance of the nondimensional constraint under $(k_1', k_2') \mapsto
(s k_1', s k_2')$: rescaling $(k_1', k_2')$ by $s$ is identical to rescaling the length scale
$R \mapsto s R$ (`Conductor-Repulsion.tex:212`). -/
theorem nondimensionalPointChargeConstraint_rescale (k₁' k₂' R s : ℝ) (r : Vec3) :
    nondimensionalPointChargeConstraint (s * k₁') (s * k₂') R r ↔
      nondimensionalPointChargeConstraint k₁' k₂' (s * R) r := by
  simp only [nondimensionalPointChargeConstraint]
  have h : (s * k₁') * (R / radius r) + (s * k₂') ^ 2 * (R / radius r) ^ 2 * cosTheta r =
      k₁' * ((s * R) / radius r) + k₂' ^ 2 * ((s * R) / radius r) ^ 2 * cosTheta r := by
    ring
  rw [h]

/-- Geometric scale invariance (`Conductor-Repulsion.tex:212`): for any $s > 0$, rescaling
$(k_1', k_2') \mapsto (s k_1', s k_2')$ dilates the surface by $s$ ($\vec{r} \mapsto s \vec{r}$)
without changing its shape. -/
theorem nondimensionalPointChargeConstraint_dilate (k₁' k₂' R : ℝ) {s : ℝ} (hs : 0 < s)
    (r : Vec3) :
    nondimensionalPointChargeConstraint (s * k₁') (s * k₂') R (s • r) ↔
      nondimensionalPointChargeConstraint k₁' k₂' R r := by
  simp only [nondimensionalPointChargeConstraint, radius_smul_of_nonneg (le_of_lt hs),
    cosTheta_smul_of_pos hs]
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have h : (s * k₁') * (R / (s * radius r)) +
      (s * k₂') ^ 2 * (R / (s * radius r)) ^ 2 * cosTheta r =
      k₁' * (R / radius r) + k₂' ^ 2 * (R / radius r) ^ 2 * cosTheta r := by
    field_simp
  rw [h]

/-- Fixing the maximum distance at $\theta = 0$ ($\cos\theta = 1$, $r = R$) in the nondimensional
constraint forces $k_1' + (k_2')^2 = 1$, yielding $k = k_1' = 1 - (k_2')^2$
(`Conductor-Repulsion.tex:212-215`). -/
theorem nondimensional_at_theta_zero {k₁' k₂' R : ℝ} (hR : 0 < R) {r : Vec3}
    (hr : radius r = R) (hθ : cosTheta r = 1) :
    nondimensionalPointChargeConstraint k₁' k₂' R r ↔ k₁' + k₂' ^ 2 = 1 := by
  rw [nondimensionalPointChargeConstraint, hr, hθ, div_self (ne_of_gt hR)]
  ring_nf

/-- Single-parameter rescaled point-charge repulsive surface $\Omega(k, R) \subset \mathbb{R}^3$
below the $xy$-plane ($z < 0$) defined by
$k \frac{R}{r} + (1 - k)\left(\frac{R}{r}\right)^2 \cos\theta = 1$ (`constraint-rescaled`). -/
def pointChargeSurface (k R : ℝ) : Set Vec3 :=
  {r : Vec3 | zCoord r < 0 ∧
    k * (R / radius r) + (1 - k) * (R / radius r) ^ 2 * cosTheta r = 1}

@[simp]
lemma mem_pointChargeSurface_iff (k R : ℝ) (r : Vec3) :
    r ∈ pointChargeSurface k R ↔
      zCoord r < 0 ∧ k * (R / radius r) + (1 - k) * (R / radius r) ^ 2 * cosTheta r = 1 :=
  Iff.rfl

/-- For every $R > 0$, the surface $\Omega(k, R)$ is the $R$-dilation of the dimensionless unit
surface $\Omega_0(k) = \Omega(k, 1)$ (`Conductor-Repulsion.tex:339`). -/
theorem pointChargeSurface_eq_image_smul (k : ℝ) {R : ℝ} (hR : 0 < R) :
    pointChargeSurface k R = (fun u : Vec3 ↦ R • u) '' pointChargeSurface k 1 := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  ext r
  constructor
  · intro hr
    refine ⟨R⁻¹ • r, ?_, smul_inv_smul₀ hR_ne r⟩
    rcases hr with ⟨hz, hEq⟩
    refine ⟨?_, ?_⟩
    · rw [zCoord_apply, PiLp.smul_apply, smul_eq_mul, ← zCoord_apply]
      exact mul_neg_of_pos_of_neg (inv_pos.2 hR) hz
    · rw [radius_smul_of_nonneg (le_of_lt (inv_pos.2 hR)), cosTheta_smul_of_pos (inv_pos.2 hR)]
      have hdiv : 1 / (R⁻¹ * radius r) = R / radius r := by field_simp
      rw [hdiv]
      exact hEq
  · rintro ⟨u, ⟨hz, hEq⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [zCoord_apply, PiLp.smul_apply, smul_eq_mul, ← zCoord_apply]
      exact mul_neg_of_pos_of_neg hR hz
    · rw [radius_smul_of_nonneg (le_of_lt hR), cosTheta_smul_of_pos hR]
      have hdiv : R / (R * radius u) = 1 / radius u := by field_simp
      rw [hdiv]
      exact hEq

/-- Every point $\vec{r} \in \Omega(k, R)$ (and hence every point of any sub-surface
$\Omega' \subseteq \Omega(k, R)$, `Conductor-Repulsion.tex:227`) satisfies the linear potential
constraint $(k R) m(\vec{r}) + ((1 - k) R^2) d(\vec{r}) = c(\vec{r})$. -/
theorem pointChargeSurface_satisfies_constraint (k R : ℝ) {r : Vec3}
    (hr : r ∈ pointChargeSurface k R) :
    (k * R) * monopolePotential r + ((1 - k) * R ^ 2) * dipolePotential r = constPotential r := by
  rcases hr with ⟨_, hEq⟩
  simp only [monopolePotential_def, dipolePotential_def, constPotential_apply]
  linarith [show (k * R) * (1 / radius r) + ((1 - k) * R ^ 2) * (cosTheta r / radius r ^ 2) =
    k * (R / radius r) + (1 - k) * (R / radius r) ^ 2 * cosTheta r by ring]

/-- Explicit positive radial solution
$r(\theta) = R \frac{k + \sqrt{k^2 + 4(1 - k)\cos\theta}}{2}$ of the rescaled point-charge surface
equation $k\frac{R}{r} + (1 - k)\left(\frac{R}{r}\right)^2 \cos\theta = 1$. -/
noncomputable def pointChargeRadius (k R cθ : ℝ) : ℝ :=
  R * ((k + Real.sqrt (k ^ 2 + 4 * (1 - k) * cθ)) / 2)

lemma pointChargeRadius_def (k R cθ : ℝ) :
    pointChargeRadius k R cθ = R * ((k + Real.sqrt (k ^ 2 + 4 * (1 - k) * cθ)) / 2) := by rfl

/-- For $k \in (0, 1)$, $R > 0$, and $c\theta > 0$, `pointChargeRadius k R cθ` is strictly
positive. -/
theorem pointChargeRadius_pos {k R cθ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hR : 0 < R) (hcθ : 0 < cθ) :
    0 < pointChargeRadius k R cθ := by
  rw [pointChargeRadius]
  have h1k : 0 < 1 - k := sub_pos.2 hk₁
  have hsqrt : 0 ≤ Real.sqrt (k ^ 2 + 4 * (1 - k) * cθ) := Real.sqrt_nonneg _
  positivity

/-- For $k \in (0, 1)$, $R > 0$, and $c\theta > 0$, `pointChargeRadius k R cθ` is the unique
positive radius $r > 0$ satisfying $k\frac{R}{r} + (1 - k)\left(\frac{R}{r}\right)^2 c\theta = 1$.
-/
theorem pointChargeRadius_unique_pos {k R cθ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hR : 0 < R) (hcθ : 0 < cθ) {r : ℝ} (hr : 0 < r) :
    k * (R / r) + (1 - k) * (R / r) ^ 2 * cθ = 1 ↔ r = pointChargeRadius k R cθ := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h1k : 0 < 1 - k := sub_pos.2 hk₁
  have h4cθ : 0 < 4 * (1 - k) * cθ := by positivity
  have hdisc_pos : 0 < k ^ 2 + 4 * (1 - k) * cθ := by positivity
  set s := Real.sqrt (k ^ 2 + 4 * (1 - k) * cθ)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hdisc_pos
  have hs_sq : s ^ 2 = k ^ 2 + 4 * (1 - k) * cθ := Real.sq_sqrt (le_of_lt hdisc_pos)
  have h_quad :
      k * (R / r) + (1 - k) * (R / r) ^ 2 * cθ = 1 ↔
        (r / R - (k + s) / 2) * (r / R - (k - s) / 2) = 0 := by
    constructor
    · intro h
      have h1 : (r / R) ^ 2 * (k * (R / r) + (1 - k) * (R / r) ^ 2 * cθ - 1) = 0 := by
        rw [h, sub_self, mul_zero]
      have h2 : (r / R) ^ 2 - k * (r / R) - (1 - k) * cθ = 0 := by
        have h_alg : (r / R) ^ 2 * (k * (R / r) + (1 - k) * (R / r) ^ 2 * cθ - 1) =
            -((r / R) ^ 2 - k * (r / R) - (1 - k) * cθ) := by
          field_simp
          ring
        linarith
      calc
        (r / R - (k + s) / 2) * (r / R - (k - s) / 2)
          = (r / R) ^ 2 - k * (r / R) - (s ^ 2 - k ^ 2) / 4 := by ring
        _ = (r / R) ^ 2 - k * (r / R) - (1 - k) * cθ := by
          rw [hs_sq]
          ring
        _ = 0 := h2
    · intro h
      have h2 : (r / R) ^ 2 - k * (r / R) - (1 - k) * cθ = 0 := by
        calc
          (r / R) ^ 2 - k * (r / R) - (1 - k) * cθ
            = (r / R) ^ 2 - k * (r / R) - (s ^ 2 - k ^ 2) / 4 := by
              rw [hs_sq]
              ring
          _ = (r / R - (k + s) / 2) * (r / R - (k - s) / 2) := by ring
          _ = 0 := h
      have h_alg : k * (R / r) + (1 - k) * (R / r) ^ 2 * cθ - 1 =
          -((R / r) ^ 2 * ((r / R) ^ 2 - k * (r / R) - (1 - k) * cθ)) := by
        field_simp
        ring
      linarith [show (R / r) ^ 2 * ((r / R) ^ 2 - k * (r / R) - (1 - k) * cθ) = 0 by
        rw [h2, mul_zero]]
  rw [h_quad, mul_eq_zero]
  have h_neg_root : r / R - (k - s) / 2 ≠ 0 := by
    have hk_lt_s : k < s := by
      rw [← Real.sqrt_sq (le_of_lt hk₀)]
      exact Real.sqrt_lt_sqrt (sq_nonneg k) (by linarith)
    have h_ratio_pos : 0 < r / R := div_pos hr hR
    linarith
  rw [or_iff_left h_neg_root, sub_eq_zero, div_eq_iff hR_ne, pointChargeRadius, mul_comm]

/-- At $\theta = 0$ ($\cos\theta = 1$), the point-charge surface radius equals $R$ for every
$k \in (0, 1)$ (`Conductor-Repulsion.tex:212-213`). -/
theorem pointChargeRadius_at_one {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) (R : ℝ) :
    pointChargeRadius k R 1 = R := by
  rw [pointChargeRadius]
  have hsq : k ^ 2 + 4 * (1 - k) * 1 = (2 - k) ^ 2 := by ring
  have h2k : 0 ≤ 2 - k := by linarith
  rw [hsq, Real.sqrt_sq h2k]
  ring

/-- At $k = 1$, the point-charge surface radius is constantly $R$ (hemispherical bowl,
`Conductor-Repulsion.tex:222`). -/
theorem pointChargeRadius_at_k_one (R cθ : ℝ) :
    pointChargeRadius 1 R cθ = R := by
  simp [pointChargeRadius]

/-- Hemispherical-bowl limit (`Conductor-Repulsion.tex:222`): as $k \to 1^-$, the radial profile
$r_k(\theta)$ converges to the constant hemisphere radius $R$. -/
theorem tendsto_pointChargeRadius_one (R cθ : ℝ) :
    Tendsto (fun k : ℝ ↦ pointChargeRadius k R cθ) (𝓝[<] 1) (𝓝 R) := by
  have hcont : Continuous (fun k : ℝ ↦ pointChargeRadius k R cθ) := by
    unfold pointChargeRadius
    fun_prop
  have h1 : Tendsto (fun k : ℝ ↦ pointChargeRadius k R cθ) (𝓝 1) (𝓝 (pointChargeRadius 1 R cθ)) :=
    hcont.tendsto 1
  rw [pointChargeRadius_at_k_one] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- For $k \in (0, 1)$ and $R > 0$, `pointChargeRadius k R` is strictly increasing in
$c\theta = \cos\theta > 0$. -/
theorem pointChargeRadius_strictMono {k R : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) (hR : 0 < R) :
    StrictMonoOn (pointChargeRadius k R) (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have h1k : 0 < 1 - k := sub_pos.2 hk₁
  have hdisc₁ : 0 ≤ k ^ 2 + 4 * (1 - k) * c₁ := by
    change 0 < c₁ at hc₁
    positivity
  have hdisc_lt : k ^ 2 + 4 * (1 - k) * c₁ < k ^ 2 + 4 * (1 - k) * c₂ := by nlinarith
  have hsqrt_lt : Real.sqrt (k ^ 2 + 4 * (1 - k) * c₁) <
      Real.sqrt (k ^ 2 + 4 * (1 - k) * c₂) :=
    Real.sqrt_lt_sqrt hdisc₁ hdisc_lt
  rw [pointChargeRadius, pointChargeRadius]
  have hfrac : (k + Real.sqrt (k ^ 2 + 4 * (1 - k) * c₁)) / 2 <
      (k + Real.sqrt (k ^ 2 + 4 * (1 - k) * c₂)) / 2 := by linarith
  exact mul_lt_mul_of_pos_left hfrac hR

/-- For $k \in (0, 1)$, $R > 0$, and $\cos\theta \in (0, 1]$, the surface distance from the origin
satisfies $r(\theta) \le R$, with equality if and only if $\cos\theta = 1$ ($\theta = 0$)
(`Conductor-Repulsion.tex:212-213`). -/
theorem pointChargeRadius_le_scale {k R cθ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hR : 0 < R) (hcθ_pos : 0 < cθ) (hcθ_le : cθ ≤ 1) :
    pointChargeRadius k R cθ ≤ R ∧ (pointChargeRadius k R cθ = R ↔ cθ = 1) := by
  have h1k : 0 < 1 - k := sub_pos.2 hk₁
  have h2k : 0 < 2 - k := by linarith
  have hdisc_pos : 0 < k ^ 2 + 4 * (1 - k) * cθ := by positivity
  have hdisc_le : k ^ 2 + 4 * (1 - k) * cθ ≤ (2 - k) ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (k ^ 2 + 4 * (1 - k) * cθ) ≤ 2 - k := by
    rw [← Real.sqrt_sq (le_of_lt h2k)]
    exact Real.sqrt_le_sqrt hdisc_le
  constructor
  · rw [pointChargeRadius]
    have hfactor : (k + Real.sqrt (k ^ 2 + 4 * (1 - k) * cθ)) / 2 ≤ 1 := by linarith
    nlinarith
  · constructor
    · intro hEq
      rw [pointChargeRadius] at hEq
      have hfactor : (k + Real.sqrt (k ^ 2 + 4 * (1 - k) * cθ)) / 2 = 1 := by
        apply mul_left_cancel₀ (ne_of_gt hR)
        linarith
      have hsqrt_eq : Real.sqrt (k ^ 2 + 4 * (1 - k) * cθ) = 2 - k := by linarith
      have hsq : k ^ 2 + 4 * (1 - k) * cθ = (2 - k) ^ 2 := by
        rw [← Real.sq_sqrt (le_of_lt hdisc_pos), hsqrt_eq]
      nlinarith
    · rintro rfl
      exact pointChargeRadius_at_one hk₀ hk₁ R

/-- The apex point $(0, 0, -R)$ on the negative $z$-axis ($\theta = 0$). -/
noncomputable def pointChargeApex (R : ℝ) : Vec3 :=
  vec3Mk 0 0 (-R)

@[simp]
lemma xCoord_pointChargeApex (R : ℝ) : xCoord (pointChargeApex R) = 0 := by
  simp [pointChargeApex]

@[simp]
lemma yCoord_pointChargeApex (R : ℝ) : yCoord (pointChargeApex R) = 0 := by
  simp [pointChargeApex]

@[simp]
lemma zCoord_pointChargeApex (R : ℝ) : zCoord (pointChargeApex R) = -R := by
  simp [pointChargeApex]

lemma radius_pointChargeApex {R : ℝ} (hR : 0 < R) :
    radius (pointChargeApex R) = R := by
  rw [pointChargeApex, radius_vec3Mk]
  simp [Real.sqrt_sq (le_of_lt hR)]

lemma cosTheta_pointChargeApex {R : ℝ} (hR : 0 < R) :
    cosTheta (pointChargeApex R) = 1 := by
  rw [cosTheta_def, zCoord_pointChargeApex, radius_pointChargeApex hR, neg_neg,
    div_self (ne_of_gt hR)]

/-- For every $k \in \mathbb{R}$ and $R > 0$, the apex $(0, 0, -R)$ lies on
`pointChargeSurface k R`. -/
theorem pointChargeApex_mem_surface (k : ℝ) {R : ℝ} (hR : 0 < R) :
    pointChargeApex R ∈ pointChargeSurface k R := by
  refine ⟨?_, ?_⟩
  · rw [zCoord_pointChargeApex, neg_lt_zero]
    exact hR
  · rw [radius_pointChargeApex hR, cosTheta_pointChargeApex hR, div_self (ne_of_gt hR)]
    ring

/-- Boundedness and unique maximum distance (`Conductor-Repulsion.tex:212-213`): every point
$\vec{r} \in \Omega(k, R)$ ($k \in (0, 1)$, $R > 0$) lies within distance $R$ of the origin, with
$r = R$ if and only if $\vec{r} = (0, 0, -R)$. -/
theorem pointChargeSurface_radius_le_scale {k R : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hR : 0 < R) {r : Vec3} (hr : r ∈ pointChargeSurface k R) :
    radius r ≤ R ∧ (radius r = R ↔ r = pointChargeApex R) := by
  rcases hr with ⟨hz, hEq⟩
  have hr_pos : 0 < radius r := radius_pos_of_zCoord_neg hz
  have hcθ_pos : 0 < cosTheta r := cosTheta_pos_of_z_neg hz
  have hcθ_le : cosTheta r ≤ 1 := cosTheta_le_one r
  have hrad_eq : radius r = pointChargeRadius k R (cosTheta r) :=
    (pointChargeRadius_unique_pos hk₀ hk₁ hR hcθ_pos hr_pos).1 hEq
  have hle := pointChargeRadius_le_scale hk₀ hk₁ hR hcθ_pos hcθ_le
  refine ⟨hrad_eq ▸ hle.1, ?_⟩
  constructor
  · intro hR_eq
    have hc1 : cosTheta r = 1 := hle.2.1 (hrad_eq.symm.trans hR_eq)
    have hz_eq : zCoord r = -R := by
      rw [cosTheta_def, hR_eq, div_eq_one_iff_eq (ne_of_gt hR)] at hc1
      linarith
    have hxy : xCoord r ^ 2 + yCoord r ^ 2 = 0 := by
      have hsq := radius_sq_eq_coords r
      rw [hR_eq, hz_eq] at hsq
      nlinarith
    have hx0 : xCoord r = 0 := by nlinarith [sq_nonneg (xCoord r), sq_nonneg (yCoord r)]
    have hy0 : yCoord r = 0 := by nlinarith [sq_nonneg (xCoord r), sq_nonneg (yCoord r)]
    ext i
    fin_cases i
    · simpa [pointChargeApex, xCoord_apply] using hx0
    · simpa [pointChargeApex, yCoord_apply] using hy0
    · simpa [pointChargeApex, zCoord_apply] using hz_eq
  · rintro rfl
    exact radius_pointChargeApex hR

/-- Explicit point on `pointChargeSurface k R` at polar cosine $c\theta \in (0, 1]$ lying in the
$xz$-plane ($y = 0$). -/
noncomputable def pointChargePointAtCos (k R cθ : ℝ) : Vec3 :=
  let r := pointChargeRadius k R cθ
  vec3Mk (r * Real.sqrt (1 - cθ ^ 2)) 0 (-r * cθ)

lemma pointChargePointAtCos_def (k R cθ : ℝ) :
    pointChargePointAtCos k R cθ =
      vec3Mk (pointChargeRadius k R cθ * Real.sqrt (1 - cθ ^ 2)) 0
        (-pointChargeRadius k R cθ * cθ) := by rfl

/-- For $k \in (0, 1)$, $R > 0$, and $c\theta \in (0, 1]$, `pointChargePointAtCos k R cθ` has
radial distance `pointChargeRadius k R cθ`, polar cosine `cθ`, and belongs to
`pointChargeSurface k R`. -/
theorem pointChargePointAtCos_mem_surface {k R cθ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hR : 0 < R) (hcθ_pos : 0 < cθ) (hcθ_le : cθ ≤ 1) :
    radius (pointChargePointAtCos k R cθ) = pointChargeRadius k R cθ ∧
      cosTheta (pointChargePointAtCos k R cθ) = cθ ∧
      pointChargePointAtCos k R cθ ∈ pointChargeSurface k R := by
  set r := pointChargeRadius k R cθ
  have hr_pos : 0 < r := pointChargeRadius_pos hk₀ hk₁ hR hcθ_pos
  have h1c : 0 ≤ 1 - cθ ^ 2 := by nlinarith
  have hrad : radius (pointChargePointAtCos k R cθ) = r := by
    rw [pointChargePointAtCos, radius_vec3Mk]
    have hsq : (r * Real.sqrt (1 - cθ ^ 2)) ^ 2 + 0 ^ 2 + (-r * cθ) ^ 2 = r ^ 2 := by
      calc
        (r * Real.sqrt (1 - cθ ^ 2)) ^ 2 + 0 ^ 2 + (-r * cθ) ^ 2
          = r ^ 2 * (Real.sqrt (1 - cθ ^ 2) ^ 2 + cθ ^ 2) := by ring
        _ = r ^ 2 * (1 - cθ ^ 2 + cθ ^ 2) := by rw [Real.sq_sqrt h1c]
        _ = r ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (le_of_lt hr_pos)]
  have hcos : cosTheta (pointChargePointAtCos k R cθ) = cθ := by
    rw [cosTheta_def, hrad, pointChargePointAtCos, zCoord_vec3Mk]
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    field_simp
    rfl
  refine ⟨hrad, hcos, ?_⟩
  refine ⟨?_, ?_⟩
  · rw [pointChargePointAtCos, zCoord_vec3Mk]
    nlinarith
  · rw [hrad, hcos]
    exact (pointChargeRadius_unique_pos hk₀ hk₁ hR hcθ_pos hr_pos).2 rfl

/-- Non-constancy of the monopole potential on `pointChargeSurface k R` for $k \in (0, 1)$ and
$R > 0$: there exist two points on `pointChargeSurface k R` with distinct monopole potentials, so
$m$ is not a scalar multiple of $c$ on `pointChargeSurface k R`. -/
theorem pointChargeSurface_monopole_nonconstant {k R : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hR : 0 < R) :
    ∃ r₁ ∈ pointChargeSurface k R, ∃ r₂ ∈ pointChargeSurface k R,
      monopolePotential r₁ ≠ monopolePotential r₂ := by
  refine ⟨pointChargeApex R, pointChargeApex_mem_surface k hR,
    pointChargePointAtCos k R (1 / 2), ?_, ?_⟩
  · exact (pointChargePointAtCos_mem_surface hk₀ hk₁ hR (by norm_num) (by norm_num)).2.2
  · intro hEq
    have hrad₁ : radius (pointChargeApex R) = R := radius_pointChargeApex hR
    have hrad₂ : radius (pointChargePointAtCos k R (1 / 2)) = pointChargeRadius k R (1 / 2) :=
      (pointChargePointAtCos_mem_surface hk₀ hk₁ hR (by norm_num) (by norm_num)).1
    rw [monopolePotential_def, monopolePotential_def, hrad₁, hrad₂, one_div, one_div,
      inv_inj] at hEq
    have hEq_cos :=
      (pointChargeRadius_le_scale hk₀ hk₁ hR (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).2.1 hEq.symm
    norm_num at hEq_cos

/-! ### Appendix B: Scale Dependence of $F_z$ (`app:Scale-Dependence-Fz`) -/

section ScaleDependence

variable {F F₀ : Type*}
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]

/-- Appendix B, Eqs. (32)–(34) (`Conductor-Repulsion.tex:328-332`): with the rescaled coefficients
$k_1 = k k_3 R$ and $k_2 = (1 - k) k_3 R^2$ ($k \in (0, 1)$, $k_3 \neq 0$, $R \neq 0$), the point
charge force satisfies
$-F_z = R^{-1} \frac{k}{1 - k} \langle m | Q | m \rangle =
R \frac{1 - k}{k} \langle d | Q | d \rangle$. -/
theorem neg_pointChargeForceZ_eq_rescaled {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c m d : validPotentials S} (hc : c ≠ 0) {k k₃ R : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1) (hk₃ : k₃ ≠ 0) (hR : R ≠ 0)
    (h_constr : (k * k₃ * R) • m + ((1 - k) * k₃ * R ^ 2) • d = k₃ • c) :
    -pointChargeForceZ S hS c m d =
        R⁻¹ * (k / (1 - k)) * ⟪(m : F), inducedChargeOp S hS c m⟫ ∧
      -pointChargeForceZ S hS c m d =
        R * ((1 - k) / k) * ⟪(d : F), inducedChargeOp S hS c d⟫ := by
  have hk_ne : k ≠ 0 := ne_of_gt hk₀
  have h1k_ne : 1 - k ≠ 0 := ne_of_gt (sub_pos.2 hk₁)
  have hk₁_ne : k * k₃ * R ≠ 0 := mul_ne_zero (mul_ne_zero hk_ne hk₃) hR
  have hk₂_ne : (1 - k) * k₃ * R ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1k_ne hk₃) (pow_ne_zero 2 hR)
  have hF₁ := pointChargeForceZ_eq_of_constraint hSymm hS hc hk₂_ne h_constr
  have hF₂ := pointChargeForceZ_eq_dipole_of_constraint hSymm hS hc hk₁_ne h_constr
  constructor
  · rw [hF₁]
    field_simp
  · rw [hF₂]
    field_simp

/-- Pushing forward a valid physical potential on the unit surface $\Omega_0$ to the dilated
surface $\Omega = R \Omega_0$ under a dilation equivalence $\Phi : F_0 \simeq_{\mathbb{R}} F$
satisfying $S(\Phi \sigma) = R \cdot \Phi(S_0 \sigma)$ (`Conductor-Repulsion.tex:339`). -/
noncomputable def dilateValidPotential {S₀ : F₀ →ₗ[ℝ] F₀} {S : F →ₗ[ℝ] F}
    (Φ : F₀ ≃ₗ[ℝ] F) {R : ℝ} (hR : 0 < R)
    (hΦ_S : ∀ σ : F₀, S (Φ σ) = R • Φ (S₀ σ)) (x₀ : validPotentials S₀) :
    validPotentials S :=
  ⟨Φ (x₀ : F₀), by
    rcases (mem_validPotentials_iff S₀ (x₀ : F₀)).1 x₀.2 with ⟨σ₀, hσ₀⟩
    rw [mem_validPotentials_iff]
    refine ⟨R⁻¹ • Φ σ₀, ?_⟩
    rw [map_smul, hΦ_S σ₀, hσ₀, smul_smul, inv_mul_cancel₀ (ne_of_gt hR), one_smul]⟩

@[simp]
lemma dilateValidPotential_coe {S₀ : F₀ →ₗ[ℝ] F₀} {S : F →ₗ[ℝ] F}
    (Φ : F₀ ≃ₗ[ℝ] F) {R : ℝ} (hR : 0 < R)
    (hΦ_S : ∀ σ : F₀, S (Φ σ) = R • Φ (S₀ σ)) (x₀ : validPotentials S₀) :
    (dilateValidPotential Φ hR hΦ_S x₀ : F) = Φ (x₀ : F₀) := by rfl

/-- Exact scaling law $S^{-1} = S_0^{-1} / R$ (`Conductor-Repulsion.tex:339`) derived from
$S(\Phi \sigma) = R \cdot \Phi(S_0 \sigma)$. -/
theorem potentialToCharge_dilate {S₀ : F₀ →ₗ[ℝ] F₀} {S : F →ₗ[ℝ] F}
    (hS₀ : IsPosDef S₀) (hS : IsPosDef S) (Φ : F₀ ≃ₗ[ℝ] F) {R : ℝ} (hR : 0 < R)
    (hΦ_S : ∀ σ : F₀, S (Φ σ) = R • Φ (S₀ σ)) (x₀ : validPotentials S₀) :
    potentialToCharge S hS (dilateValidPotential Φ hR hΦ_S x₀) =
      R⁻¹ • Φ (potentialToCharge S₀ hS₀ x₀) := by
  apply injective_of_posDef hS
  rw [apply_potentialToCharge, dilateValidPotential_coe, map_smul, hΦ_S,
    apply_potentialToCharge, smul_smul, inv_mul_cancel₀ (ne_of_gt hR), one_smul]

/-- Exact scaling law $Q = Q_0 / R$ (`Conductor-Repulsion.tex:339`) derived from $S = R S_0$ and
surface-measure scaling $\langle \Phi x, \Phi y \rangle_F = R^2 \langle x, y \rangle_{F_0}$. -/
theorem inducedChargeOp_dilate {S₀ : F₀ →ₗ[ℝ] F₀} {S : F →ₗ[ℝ] F}
    (hS₀ : IsPosDef S₀) (hS : IsPosDef S) (Φ : F₀ ≃ₗ[ℝ] F) {R : ℝ} (hR : 0 < R)
    (hΦ_inner : ∀ x y : F₀, ⟪Φ x, Φ y⟫ = R ^ 2 * ⟪x, y⟫)
    (hΦ_S : ∀ σ : F₀, S (Φ σ) = R • Φ (S₀ σ))
    (c₀ x₀ : validPotentials S₀) :
    inducedChargeOp S hS (dilateValidPotential Φ hR hΦ_S c₀)
        (dilateValidPotential Φ hR hΦ_S x₀) =
      R⁻¹ • Φ (inducedChargeOp S₀ hS₀ c₀ x₀) := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  simp only [inducedChargeOp_apply, potentialToCharge_dilate hS₀ hS Φ hR hΦ_S,
    dilateValidPotential_coe, inner_smul_right, hΦ_inner]
  have hfrac : (R⁻¹ * (R ^ 2 * ⟪(c₀ : F₀), potentialToCharge S₀ hS₀ x₀⟫)) /
      (R⁻¹ * (R ^ 2 * ⟪(c₀ : F₀), potentialToCharge S₀ hS₀ c₀⟫)) =
      ⟪(c₀ : F₀), potentialToCharge S₀ hS₀ x₀⟫ / ⟪(c₀ : F₀), potentialToCharge S₀ hS₀ c₀⟫ := by
    have hcoeff : R⁻¹ * R ^ 2 ≠ 0 := mul_ne_zero (inv_ne_zero hR_ne) (pow_ne_zero 2 hR_ne)
    rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ hcoeff]
  rw [hfrac, map_sub, map_smul, smul_sub, smul_smul, smul_smul, mul_comm R⁻¹]

/-- General bilinear scaling identity under dilation $\Phi : F_0 \simeq_{\mathbb{R}} F$: if
$x = a \Phi(x_0)$ and $y = b \Phi(y_0)$, then
$\langle x | Q | y \rangle_F = R \cdot a \cdot b \cdot \langle x_0 | Q_0 | y_0 \rangle_{F_0}$
(combining $dA_\Omega = R^2 dA_{\Omega_0}$ with $Q = R^{-1} Q_0$). -/
theorem inner_inducedChargeOp_dilate {S₀ : F₀ →ₗ[ℝ] F₀} {S : F →ₗ[ℝ] F}
    (hS₀ : IsPosDef S₀) (hS : IsPosDef S) (Φ : F₀ ≃ₗ[ℝ] F) {R : ℝ} (hR : 0 < R)
    (hΦ_inner : ∀ x y : F₀, ⟪Φ x, Φ y⟫ = R ^ 2 * ⟪x, y⟫)
    (hΦ_S : ∀ σ : F₀, S (Φ σ) = R • Φ (S₀ σ))
    {c₀ x₀ y₀ : validPotentials S₀} {c x y : validPotentials S} {a b : ℝ}
    (hc : (c : F) = Φ (c₀ : F₀))
    (hx : (x : F) = a • Φ (x₀ : F₀)) (hy : (y : F) = b • Φ (y₀ : F₀)) :
    ⟪(x : F), inducedChargeOp S hS c y⟫ =
      R * a * b * ⟪(x₀ : F₀), inducedChargeOp S₀ hS₀ c₀ y₀⟫ := by
  have hc' : c = dilateValidPotential Φ hR hΦ_S c₀ := Subtype.ext hc
  have hy' : y = b • dilateValidPotential Φ hR hΦ_S y₀ := Subtype.ext hy
  rw [hc', hy', hx, map_smul, inducedChargeOp_dilate hS₀ hS Φ hR hΦ_inner hΦ_S c₀ y₀,
    inner_smul_left, inner_smul_right, inner_smul_right, hΦ_inner]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  change a * (b * (R⁻¹ * (R ^ 2 * ⟪(x₀ : F₀), inducedChargeOp S₀ hS₀ c₀ y₀⟫))) = _
  field_simp

/-- Derived scaling laws for the monopole ($R^{-1}$), dipole ($R^{-3}$), and quadrupole ($R^{-5}$)
$Q$-quadratic forms (`Conductor-Repulsion.tex:335-340`, `258`). -/
theorem quadratic_form_dilate_scales {S₀ : F₀ →ₗ[ℝ] F₀} {S : F →ₗ[ℝ] F}
    (hS₀ : IsPosDef S₀) (hS : IsPosDef S) (Φ : F₀ ≃ₗ[ℝ] F) {R : ℝ} (hR : 0 < R)
    (hΦ_inner : ∀ x y : F₀, ⟪Φ x, Φ y⟫ = R ^ 2 * ⟪x, y⟫)
    (hΦ_S : ∀ σ : F₀, S (Φ σ) = R • Φ (S₀ σ))
    {c₀ m₀ d₀ q₀ : validPotentials S₀} {c m d q : validPotentials S}
    (hc : (c : F) = Φ (c₀ : F₀))
    (hm : (m : F) = R⁻¹ • Φ (m₀ : F₀))
    (hd : (d : F) = (R ^ 2)⁻¹ • Φ (d₀ : F₀))
    (hq : (q : F) = (R ^ 3)⁻¹ • Φ (q₀ : F₀)) :
    ⟪(m : F), inducedChargeOp S hS c m⟫ = R⁻¹ * ⟪(m₀ : F₀), inducedChargeOp S₀ hS₀ c₀ m₀⟫ ∧
      ⟪(d : F), inducedChargeOp S hS c d⟫ =
        (R ^ 3)⁻¹ * ⟪(d₀ : F₀), inducedChargeOp S₀ hS₀ c₀ d₀⟫ ∧
      ⟪(q : F), inducedChargeOp S hS c q⟫ =
        (R ^ 5)⁻¹ * ⟪(q₀ : F₀), inducedChargeOp S₀ hS₀ c₀ q₀⟫ := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_inducedChargeOp_dilate hS₀ hS Φ hR hΦ_inner hΦ_S hc hm hm]
    field_simp
  · rw [inner_inducedChargeOp_dilate hS₀ hS Φ hR hΦ_inner hΦ_S hc hd hd]
    field_simp
  · rw [inner_inducedChargeOp_dilate hS₀ hS Φ hR hΦ_inner hΦ_S hc hq hq]
    field_simp

/-- Appendix B, Eq. (37) (`scale-independent-force`): deriving the exact $R^{-2}$ scale dependence
of the point-charge repulsive force from geometric dilation $\Phi : F_0 \simeq_{\mathbb{R}} F$
($dA_\Omega = R^2 dA_{\Omega_0}$, $S = R S_0$, $c = c_0$, $m = R^{-1} m_0$, $d = R^{-2} d_0$)
on the rescaled surface family $k |m_0\rangle + (1 - k) |d_0\rangle = |c_0\rangle$:
$$F_z = -R^{-2} \frac{k}{1 - k} \langle m_0 | Q_0 | m_0 \rangle_0 =
-R^{-2} \frac{1 - k}{k} \langle d_0 | Q_0 | d_0 \rangle_0.$$ -/
theorem pointChargeForceZ_scale_dependence {S₀ : F₀ →ₗ[ℝ] F₀} {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS₀ : IsPosDef S₀) (hS : IsPosDef S)
    (Φ : F₀ ≃ₗ[ℝ] F) {R k : ℝ} (hR : 0 < R) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hΦ_inner : ∀ x y : F₀, ⟪Φ x, Φ y⟫ = R ^ 2 * ⟪x, y⟫)
    (hΦ_S : ∀ σ : F₀, S (Φ σ) = R • Φ (S₀ σ))
    {c₀ m₀ d₀ : validPotentials S₀} (hc₀ : c₀ ≠ 0)
    {c m d : validPotentials S}
    (hc : (c : F) = Φ (c₀ : F₀))
    (hm : (m : F) = R⁻¹ • Φ (m₀ : F₀))
    (hd : (d : F) = (R ^ 2)⁻¹ • Φ (d₀ : F₀))
    (h_constr₀ : k • m₀ + (1 - k) • d₀ = c₀) :
    pointChargeForceZ S hS c m d =
        -(R ^ 2)⁻¹ * (k / (1 - k)) * ⟪(m₀ : F₀), inducedChargeOp S₀ hS₀ c₀ m₀⟫ ∧
      pointChargeForceZ S hS c m d =
        -(R ^ 2)⁻¹ * ((1 - k) / k) * ⟪(d₀ : F₀), inducedChargeOp S₀ hS₀ c₀ d₀⟫ := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hc₀
    apply Subtype.ext
    apply Φ.injective
    rw [Submodule.coe_zero, map_zero, ← hc, h0, Submodule.coe_zero]
  have h_constr : (k * 1 * R) • m + ((1 - k) * 1 * R ^ 2) • d = (1 : ℝ) • c := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, one_smul, hm, hd, hc, smul_smul]
    have h1 : k * 1 * R * R⁻¹ = k := by field_simp
    have h2 : (1 - k) * 1 * R ^ 2 * (R ^ 2)⁻¹ = 1 - k := by field_simp
    rw [h1, h2, ← map_smul, ← map_smul, ← map_add]
    exact congrArg Φ (congrArg Subtype.val h_constr₀)
  rcases neg_pointChargeForceZ_eq_rescaled hSymm hS hc_ne hk₀ hk₁ one_ne_zero hR_ne h_constr with
    ⟨h1, h2⟩
  have hm_scale : ⟪(m : F), inducedChargeOp S hS c m⟫ =
      R⁻¹ * ⟪(m₀ : F₀), inducedChargeOp S₀ hS₀ c₀ m₀⟫ := by
    rw [inner_inducedChargeOp_dilate hS₀ hS Φ hR hΦ_inner hΦ_S hc hm hm]
    field_simp
  have hd_scale : ⟪(d : F), inducedChargeOp S hS c d⟫ =
      (R ^ 3)⁻¹ * ⟪(d₀ : F₀), inducedChargeOp S₀ hS₀ c₀ d₀⟫ := by
    rw [inner_inducedChargeOp_dilate hS₀ hS Φ hR hΦ_inner hΦ_S hc hd hd]
    field_simp
  rw [hm_scale] at h1
  rw [hd_scale] at h2
  constructor
  · have h1' : pointChargeForceZ S hS c m d =
        -(R⁻¹ * (k / (1 - k)) * (R⁻¹ * ⟪(m₀ : F₀), inducedChargeOp S₀ hS₀ c₀ m₀⟫)) := by
      linarith
    rw [h1']
    field_simp
  · have h2' : pointChargeForceZ S hS c m d =
        -(R * ((1 - k) / k) * ((R ^ 3)⁻¹ * ⟪(d₀ : F₀), inducedChargeOp S₀ hS₀ c₀ d₀⟫)) := by
      linarith
    rw [h2']
    field_simp

end ScaleDependence

end Papers.arxiv_2308_11697
