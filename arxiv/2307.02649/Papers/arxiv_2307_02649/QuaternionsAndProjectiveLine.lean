module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Periodic discrete Darboux transforms", arXiv:2307.02649 (arXiv:2307.02649v1),
   https://arxiv.org/abs/2307.02649v1, DOI: https://doi.org/10.1016/j.difgeo.2023.102065.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Sphere.ProjectiveLine
public import PaperLib.Analysis.Fourier.QuaternionFourier
public import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# Quaternionic Algebra, Reflections, and the Projective Line $\mathbb{HP}^1$

Quaternionic algebraic foundations, Cayley–Dickson coordinates, Householder reflections, and the
right quaternionic projective line $\mathbb{HP}^1 = \mathbb{P}(\mathbb{H}^2)$ with affine charts,
gauge automorphisms, and direct-sum line projections under standard Lean axioms, supporting the
formalization of Cho, Leschke, and Ogata, *Periodic discrete Darboux transforms*
(`arXiv:2307.02649v1`).

## Main declarations

- **Quaternion inner product, subspaces, Cayley–Dickson pairs, and reflections** (reusing
  `Quaternion.quatI`, `Quaternion.quatJ`, `Quaternion.quatK` from
  `PaperLib.Analysis.Fourier.QuaternionFourier`):
  `Papers.arxiv_2307_02649.inner_eq_re_mul_star`,
  `Papers.arxiv_2307_02649.re_mul_comm_real`, `Papers.arxiv_2307_02649.re_star_mul_eq_inner`,
  `Papers.arxiv_2307_02649.add_star_self_eq_two_re`,
  `Papers.arxiv_2307_02649.star_add_self_eq_two_re`,
  `Papers.arxiv_2307_02649.inv_eq_norm_sq_inv_smul_star`,
  `Papers.arxiv_2307_02649.pureQuat`,
  `Papers.arxiv_2307_02649.jkPlane`, `Papers.arxiv_2307_02649.complexToQuat`,
  `Papers.arxiv_2307_02649.quatOfComplexPair`,
  `Papers.arxiv_2307_02649.quatOfComplexPair_mul_inv`,
  `Papers.arxiv_2307_02649.mul_star_mul_self`,
  `Papers.arxiv_2307_02649.IsHyperplaneReflection`,
  `Papers.arxiv_2307_02649.norm_sub_eq_of_isHyperplaneReflection`.
- **Right quaternionic space $\mathbb{H}^2$, projective line $\mathbb{HP}^1$, and charts**:
  `Papers.arxiv_2307_02649.quatMatMap`, `Papers.arxiv_2307_02649.quatMatEquiv`,
  `Papers.arxiv_2307_02649.quatDiagEquiv`, `Papers.arxiv_2307_02649.QuatProjLine`,
  `Papers.arxiv_2307_02649.eVec`, `Papers.arxiv_2307_02649.affineLift`,
  `Papers.arxiv_2307_02649.curveGauge`, `Papers.arxiv_2307_02649.affineChartPt`,
  `Papers.arxiv_2307_02649.inftyPt`,
  `Papers.arxiv_2307_02649.eq_inftyPt_or_exists_affineChartPt`,
  `Papers.arxiv_2307_02649.quatProjLineEquivOnePoint`,
  `Papers.arxiv_2307_02649.quatProjLineEquivTauCeti`,
  `Papers.arxiv_2307_02649.quatProjLineEquivSphere4`, `Papers.arxiv_2307_02649.lineProj`.

## Source correspondence

Corresponds to `discreteDarboux.tex` (`arXiv:2307.02649v1`):
- §2:
  quaternionic identifications $\mathbb{R}^4 \cong \mathbb{H}$ and
  $\mathbb{R}^3 \cong \mathrm{Im}\,\mathbb{H}$, projective model $\mathbb{HP}^1$, gauge map
  $\mathcal{G} = (e \ \psi)$, line projections, Cayley–Dickson quotients, and hyperplane
  reflections.
- §3: direct-sum splitting
  $\underline{\mathbb{H}}^2 = L_i \oplus L_j$ and discrete reflection symmetries.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02649

open Metric MulOpposite Set Topology
open Quaternion (quatI quatJ quatK)
open scoped LinearAlgebra.Projectivization OnePoint Quaternion RealInnerProductSpace RightActions

/-! ### 1. Quaternion units, subspaces, Cayley–Dickson pairs, and Householder identity -/

@[scoped simp] theorem quatI_ne_zero : quatI ≠ 0 :=
  fun h ↦ by have h1 := congrArg QuaternionAlgebra.imI h; simp at h1
@[scoped simp] theorem quatJ_ne_zero : quatJ ≠ 0 :=
  fun h ↦ by have h1 := congrArg QuaternionAlgebra.imJ h; simp at h1
@[scoped simp] theorem quatK_ne_zero : quatK ≠ 0 :=
  fun h ↦ by have h1 := congrArg QuaternionAlgebra.imK h; simp at h1
/-- Hamilton's relation $\mathbf{i}\mathbf{j}\mathbf{k} = -1$. -/
@[scoped grind =] theorem quatI_mul_quatJ_mul_quatK :
    quatI * quatJ * quatK = -1 := by
  rw [Quaternion.quatI_mul_quatJ, Quaternion.quatK_mul_quatK]
@[scoped simp, scoped grind =] theorem inv_quatI : quatI⁻¹ = -quatI := by
  simp [Quaternion.inv_def, Quaternion.normSq_def']
@[scoped simp, scoped grind =] theorem inv_quatJ : quatJ⁻¹ = -quatJ := by
  simp [Quaternion.inv_def, Quaternion.normSq_def']
@[scoped simp, scoped grind =] theorem inv_quatK : quatK⁻¹ = -quatK := by
  simp [Quaternion.inv_def, Quaternion.normSq_def']

/-- The Euclidean inner product on $\mathbb{H} \cong \mathbb{R}^4$ is $\mathrm{Re}(a\bar{b})$. -/
theorem inner_eq_re_mul_star (a b : ℍ[ℝ]) : ⟪a, b⟫ = (a * star b).re := Quaternion.inner_def a b
/-- The real part of a quaternion product is symmetric: $\mathrm{Re}(ab) = \mathrm{Re}(ba)$. -/
theorem re_mul_comm_real (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring
/-- Equivalently, $\mathrm{Re}(\bar{a}b) = \langle a, b \rangle$ for $a, b \in \mathbb{H}$. -/
theorem re_star_mul_eq_inner (a b : ℍ[ℝ]) : (star a * b).re = ⟪a, b⟫ := by
  rw [inner_eq_re_mul_star, ← Quaternion.re_star (a * star b), star_mul, star_star,
    re_mul_comm_real]
/-- Adding a quaternion to its conjugate extracts twice its real part as a central scalar. -/
theorem add_star_self_eq_two_re (a : ℍ[ℝ]) : a + star a = ((2 * a.re : ℝ) : ℍ[ℝ]) :=
  Quaternion.self_add_star' a
/-- Adding the conjugate of a quaternion to the quaternion extracts twice its real part. -/
theorem star_add_self_eq_two_re (a : ℍ[ℝ]) : star a + a = ((2 * a.re : ℝ) : ℍ[ℝ]) :=
  Quaternion.star_add_self' a
/-- The multiplicative inverse in $\mathbb{H}$ is $\|q\|^{-2} \bar{q}$ (including at $q = 0$). -/
theorem inv_eq_norm_sq_inv_smul_star {q : ℍ[ℝ]} : q⁻¹ = (‖q‖ ^ 2)⁻¹ • star q := by
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, sq]

/-- The $3$-dimensional real subspace $\mathrm{Im}\,\mathbb{H} = \{q \in \mathbb{H} \mid
\mathrm{Re}\,q = 0\}$ of purely imaginary quaternions. -/
def pureQuat : Submodule ℝ ℍ[ℝ] := LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))
theorem pureQuat_def : (pureQuat : Set ℍ[ℝ]) = {q : ℍ[ℝ] | q.re = 0} := by rfl
@[simp, grind =] theorem mem_pureQuat_iff (q : ℍ[ℝ]) : q ∈ pureQuat ↔ q.re = 0 := by rfl
/-- Conjugation negates purely imaginary quaternions. -/
theorem star_eq_neg_of_mem_pureQuat {q : ℍ[ℝ]} (hq : q ∈ pureQuat) : star q = -q :=
  Quaternion.star_eq_neg.2 hq
/-- The quaternion unit $\mathbf{i}$ is purely imaginary. -/
theorem quatI_mem_pureQuat : quatI ∈ pureQuat := by simp
/-- The quaternion unit $\mathbf{j}$ is purely imaginary. -/
theorem quatJ_mem_pureQuat : quatJ ∈ pureQuat := by simp
/-- The quaternion unit $\mathbf{k}$ is purely imaginary. -/
theorem quatK_mem_pureQuat : quatK ∈ pureQuat := by simp
/-- The imaginary part of any quaternion lies in `pureQuat`. -/
theorem im_mem_pureQuat (q : ℍ[ℝ]) : q.im ∈ pureQuat := by simp

/-- The $2$-dimensional $\mathbf{j}\mathbf{k}$-plane $\mathrm{Span}_{\mathbb{R}}\{\mathbf{j},
\mathbf{k}\} = \{q \in \mathbb{H} \mid \mathrm{Re}\,q = 0 \wedge q_{\mathbf{i}} = 0\}$. -/
def jkPlane : Submodule ℝ ℍ[ℝ] :=
  pureQuat ⊓ LinearMap.ker (QuaternionAlgebra.imIₗ (-1 : ℝ) 0 (-1))
theorem jkPlane_def : (jkPlane : Set ℍ[ℝ]) = {q : ℍ[ℝ] | q.re = 0 ∧ q.imI = 0} := by rfl
@[simp, grind =] theorem mem_jkPlane_iff (q : ℍ[ℝ]) : q ∈ jkPlane ↔ q.re = 0 ∧ q.imI = 0 := by rfl
/-- The $\mathbf{j}\mathbf{k}$-plane lies inside the purely imaginary quaternions. -/
theorem jkPlane_le_pureQuat : jkPlane ≤ pureQuat := inf_le_left
/-- The quaternion unit $\mathbf{j}$ lies in `jkPlane`. -/
theorem quatJ_mem_jkPlane : quatJ ∈ jkPlane := by simp
/-- The quaternion unit $\mathbf{k}$ lies in `jkPlane`. -/
theorem quatK_mem_jkPlane : quatK ∈ jkPlane := by simp

/-- The canonical isometric ring embedding $\mathbb{C} \hookrightarrow \mathbb{H}$ sending
$x + i y \mapsto x + y\mathbf{i}$. -/
def complexToQuat : ℂ →+* ℍ[ℝ] := Quaternion.ofComplex.toRingHom
theorem complexToQuat_def (z : ℂ) : complexToQuat z = ⟨z.re, z.im, 0, 0⟩ := by rfl
@[simp, grind =] theorem re_complexToQuat (z : ℂ) : (complexToQuat z).re = z.re := by rfl
@[simp, grind =] theorem imI_complexToQuat (z : ℂ) : (complexToQuat z).imI = z.im := by rfl
@[simp, grind =] theorem imJ_complexToQuat (z : ℂ) : (complexToQuat z).imJ = 0 := by rfl
@[simp, grind =] theorem imK_complexToQuat (z : ℂ) : (complexToQuat z).imK = 0 := by rfl
/-- `complexToQuat` is injective. -/
theorem complexToQuat_injective : Function.Injective complexToQuat := fun _ _ h ↦
  Complex.ext (congrArg QuaternionAlgebra.re h) (congrArg QuaternionAlgebra.imI h)
@[simp, grind =] theorem complexToQuat_inj {z w : ℂ} :
    complexToQuat z = complexToQuat w ↔ z = w := complexToQuat_injective.eq_iff
@[simp, grind =] theorem complexToQuat_ofReal (r : ℝ) : complexToQuat (r : ℂ) = (r : ℍ[ℝ]) := by rfl
@[simp, grind =] theorem complexToQuat_I : complexToQuat Complex.I = quatI := by ext <;> simp
@[simp, grind =] theorem star_complexToQuat (z : ℂ) :
    star (complexToQuat z) = complexToQuat (star z) := by ext <;> simp
@[simp, grind =] theorem norm_complexToQuat (z : ℂ) : ‖complexToQuat z‖ = ‖z‖ := by
  have hsq : ‖complexToQuat z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  nlinarith [norm_nonneg (complexToQuat z), norm_nonneg z]
/-- `complexToQuat` commutes with multiplicative inversion. -/
@[grind =] theorem complexToQuat_inv (z : ℂ) : complexToQuat z⁻¹ = (complexToQuat z)⁻¹ :=
  map_inv₀ complexToQuat z
/-- Left multiplication by $\mathbf{j}$ intertwines complex conjugation:
$\mathbf{j} z = \bar{z} \mathbf{j}$. -/
theorem quatJ_mul_complexToQuat (z : ℂ) :
    quatJ * complexToQuat z = complexToQuat (star z) * quatJ := by ext <;> simp
/-- Right multiplication by $\mathbf{j}$ intertwines complex conjugation:
$z \mathbf{j} = \mathbf{j} \bar{z}$. -/
theorem complexToQuat_mul_quatJ (z : ℂ) :
    complexToQuat z * quatJ = quatJ * complexToQuat (star z) := by
  simpa only [star_star] using (quatJ_mul_complexToQuat (star z)).symm

/-- Left-$\mathbf{j}$ Cayley–Dickson decomposition $(z_0, z_1) \mapsto z_0 + \mathbf{j} z_1$. -/
def quatOfComplexPair (z₀ z₁ : ℂ) : ℍ[ℝ] := complexToQuat z₀ + quatJ * complexToQuat z₁
theorem quatOfComplexPair_def (z₀ z₁ : ℂ) :
    quatOfComplexPair z₀ z₁ = complexToQuat z₀ + quatJ * complexToQuat z₁ := by rfl
@[simp, grind =] theorem re_quatOfComplexPair (z₀ z₁ : ℂ) :
    (quatOfComplexPair z₀ z₁).re = z₀.re := by simp [quatOfComplexPair]
@[simp, grind =] theorem imI_quatOfComplexPair (z₀ z₁ : ℂ) :
    (quatOfComplexPair z₀ z₁).imI = z₀.im := by simp [quatOfComplexPair]
@[simp, grind =] theorem imJ_quatOfComplexPair (z₀ z₁ : ℂ) :
    (quatOfComplexPair z₀ z₁).imJ = z₁.re := by simp [quatOfComplexPair]
@[simp, grind =] theorem imK_quatOfComplexPair (z₀ z₁ : ℂ) :
    (quatOfComplexPair z₀ z₁).imK = -z₁.im := by simp [quatOfComplexPair]
@[simp, grind =] theorem quatOfComplexPair_zero_right (z₀ : ℂ) :
    quatOfComplexPair z₀ 0 = complexToQuat z₀ := by simp [quatOfComplexPair]
@[simp, grind =] theorem quatOfComplexPair_zero_left (z₁ : ℂ) :
    quatOfComplexPair 0 z₁ = quatJ * complexToQuat z₁ := by simp [quatOfComplexPair]
/-- Every quaternion is uniquely represented in left-$\mathbf{j}$ Cayley–Dickson form. -/
theorem eq_quatOfComplexPair (q : ℍ[ℝ]) :
    q = quatOfComplexPair ⟨q.re, q.imI⟩ ⟨q.imJ, -q.imK⟩ := by ext <;> simp
@[simp, grind =] theorem quatOfComplexPair_inj {a₀ a₁ b₀ b₁ : ℂ} :
    quatOfComplexPair a₀ a₁ = quatOfComplexPair b₀ b₁ ↔ a₀ = b₀ ∧ a₁ = b₁ := by
  refine ⟨fun h ↦ ⟨Complex.ext (by simpa using congrArg QuaternionAlgebra.re h)
      (by simpa using congrArg QuaternionAlgebra.imI h),
    Complex.ext (by simpa using congrArg QuaternionAlgebra.imJ h) ?_⟩, ?_⟩
  · simpa only [imK_quatOfComplexPair, neg_inj] using congrArg QuaternionAlgebra.imK h
  · rintro ⟨rfl, rfl⟩; rfl
@[simp, grind =] theorem quatOfComplexPair_add (a₀ a₁ b₀ b₁ : ℂ) :
    quatOfComplexPair a₀ a₁ + quatOfComplexPair b₀ b₁ = quatOfComplexPair (a₀ + b₀) (a₁ + b₁) := by
  simp only [quatOfComplexPair, map_add, mul_add]; abel
@[simp, grind =] theorem quatOfComplexPair_sub (a₀ a₁ b₀ b₁ : ℂ) :
    quatOfComplexPair a₀ a₁ - quatOfComplexPair b₀ b₁ = quatOfComplexPair (a₀ - b₀) (a₁ - b₁) := by
  simp only [quatOfComplexPair, map_sub, mul_sub]; abel
@[simp, grind =] theorem quatOfComplexPair_neg (z₀ z₁ : ℂ) :
    -quatOfComplexPair z₀ z₁ = quatOfComplexPair (-z₀) (-z₁) := by
  simp only [quatOfComplexPair, map_neg, mul_neg]; abel
@[simp, grind =] theorem smul_quatOfComplexPair (r : ℝ) (z₀ z₁ : ℂ) :
    r • quatOfComplexPair z₀ z₁ = quatOfComplexPair (r • z₀) (r • z₁) := by ext <;> simp [mul_neg]
@[simp, grind =] theorem star_quatOfComplexPair (z₀ z₁ : ℂ) :
    star (quatOfComplexPair z₀ z₁) = quatOfComplexPair (star z₀) (-z₁) := by ext <;> simp
/-- Squared Euclidean norm in left-$\mathbf{j}$ Cayley–Dickson coordinates. -/
theorem norm_quatOfComplexPair_sq (z₀ z₁ : ℂ) :
    ‖quatOfComplexPair z₀ z₁‖ ^ 2 = ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
    ← Complex.normSq_eq_norm_sq z₀, ← Complex.normSq_eq_norm_sq z₁,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [re_quatOfComplexPair, imI_quatOfComplexPair, imJ_quatOfComplexPair,
    imK_quatOfComplexPair]; ring
@[simp, grind =] theorem quatOfComplexPair_mul (a₀ a₁ b₀ b₁ : ℂ) :
    quatOfComplexPair a₀ a₁ * quatOfComplexPair b₀ b₁ =
      quatOfComplexPair (a₀ * b₀ - star a₁ * b₁) (a₁ * b₀ + star a₀ * b₁) := by
  ext <;> simp <;> ring
/-- Right quotient formula in left-$\mathbf{j}$ Cayley–Dickson coordinates. -/
theorem quatOfComplexPair_mul_inv (a₀ a₁ b₀ b₁ : ℂ) :
    quatOfComplexPair a₀ a₁ * (quatOfComplexPair b₀ b₁)⁻¹ =
      (‖quatOfComplexPair b₀ b₁‖ ^ 2)⁻¹ •
        quatOfComplexPair (a₀ * star b₀ + star a₁ * b₁) (a₁ * star b₀ - star a₀ * b₁) := by
  rw [inv_eq_norm_sq_inv_smul_star, mul_smul_comm, star_quatOfComplexPair, quatOfComplexPair_mul]
  simp [sub_eq_add_neg]

/-- Universal quaternionic Householder identity:
$T \bar{v} T = 2\langle T, v \rangle T - \|T\|^2 v$ for all $T, v \in \mathbb{H}$. -/
theorem mul_star_mul_self (T v : ℍ[ℝ]) :
    T * star v * T = (2 * ⟪T, v⟫) • T - (‖T‖ ^ 2) • v := by
  have htr : T * star v + v * star T = ((2 * ⟪T, v⟫ : ℝ) : ℍ[ℝ]) := by
    simpa [inner_eq_re_mul_star] using add_star_self_eq_two_re (T * star v)
  calc T * star v * T = (T * star v + v * star T) * T - v * (star T * T) := by
        rw [add_mul, mul_assoc v, add_sub_cancel_right]
    _ = (2 * ⟪T, v⟫) • T - (‖T‖ ^ 2) • v := by
        rw [htr, Quaternion.coe_mul_eq_smul, Quaternion.star_mul_self,
          Quaternion.normSq_eq_norm_mul_self, ← sq, Quaternion.mul_coe_eq_smul]

/-- Two indexed families $x, \hat{x} : \iota \to \mathbb{H}$ are related on $S \subseteq \iota$ by
an affine Euclidean hyperplane reflection if there exist a unit normal $u \in \mathbb{H}$ and an
offset $h \in \mathbb{R}$ such that $\hat{x}_i = x_i - 2(\langle x_i, u \rangle - h) u$ on $S$. -/
def IsHyperplaneReflection {ι : Type*} (x xHat : ι → ℍ[ℝ]) (S : Set ι) : Prop :=
  ∃ (u : ℍ[ℝ]) (h : ℝ), ‖u‖ = 1 ∧ ∀ i ∈ S, xHat i = x i - (2 * (⟪x i, u⟫ - h)) • u
theorem isHyperplaneReflection_iff {ι : Type*} {x xHat : ι → ℍ[ℝ]} {S : Set ι} :
    IsHyperplaneReflection x xHat S ↔
      ∃ (u : ℍ[ℝ]) (h : ℝ), ‖u‖ = 1 ∧ ∀ i ∈ S, xHat i = x i - (2 * (⟪x i, u⟫ - h)) • u := by rfl
/-- `IsHyperplaneReflection` is symmetric because Householder reflections are involutions. -/
theorem IsHyperplaneReflection.symm {ι : Type*} {x xHat : ι → ℍ[ℝ]} {S : Set ι}
    (h : IsHyperplaneReflection x xHat S) : IsHyperplaneReflection xHat x S := by
  rcases h with ⟨u, c, hu, hS⟩
  have hu_inner : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  refine ⟨u, c, hu, fun i hi ↦ ?_⟩
  have hxi := hS i hi
  have hinner : ⟪xHat i, u⟫ - c = -(⟪x i, u⟫ - c) := by
    rw [hxi, inner_sub_left, inner_smul_left, hu_inner]; simp only [conj_trivial]; ring
  rw [hinner, hxi]; module
/-- An affine hyperplane reflection preserves all pairwise Euclidean distances on $S$. -/
theorem norm_sub_eq_of_isHyperplaneReflection {ι : Type*} {x xHat : ι → ℍ[ℝ]} {S : Set ι}
    (hrefl : IsHyperplaneReflection x xHat S) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    ‖xHat i - xHat j‖ = ‖x i - x j‖ := by
  rcases hrefl with ⟨u, h, hu, hS⟩
  set d : ℍ[ℝ] := x i - x j
  have hdiff : xHat i - xHat j = d - (2 * ⟪d, u⟫) • u := by
    rw [hS i hi, hS j hj]
    have hinner : 2 * (⟪x i, u⟫ - h) - 2 * (⟪x j, u⟫ - h) = 2 * ⟪d, u⟫ := by
      simp only [d, inner_sub_left]; ring
    calc (x i - (2 * (⟪x i, u⟫ - h)) • u) - (x j - (2 * (⟪x j, u⟫ - h)) • u)
        = d - (2 * (⟪x i, u⟫ - h) - 2 * (⟪x j, u⟫ - h)) • u := by module
      _ = d - (2 * ⟪d, u⟫) • u := by rw [hinner]
  have hsq : ‖xHat i - xHat j‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, Real.norm_eq_abs,
      mul_one, sq_abs]; ring
  nlinarith [norm_nonneg (xHat i - xHat j), norm_nonneg d]

/-! ### 2. Right quaternionic space $\mathbb{H}^2$, projective line $\mathbb{HP}^1$, and charts -/

/-- Right quaternion scalar multiplication on `![a, b]` acts componentwise on the right. -/
@[scoped grind =] theorem op_smul_pair (a b q : ℍ[ℝ]) :
    (![a, b] : Fin 2 → ℍ[ℝ]) <• q = ![a * q, b * q] := funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- Left multiplication by a $2 \times 2$ quaternion matrix $\begin{psmallmatrix} a & b \\ c & d
\end{psmallmatrix}$ as a right-$\mathbb{H}$-linear endomorphism of $\mathbb{H}^2$. -/
def quatMatMap (a b c d : ℍ[ℝ]) : (Fin 2 → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) where
  toFun v := ![a * v 0 + b * v 1, c * v 0 + d * v 1]
  map_add' u v := funext <| Fin.forall_fin_two.2
    ⟨by simp only [Pi.add_apply, Matrix.cons_val_zero, mul_add]; abel,
     by simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero, mul_add]; abel⟩
  map_smul' s v := funext <| Fin.forall_fin_two.2
    ⟨by simp [Pi.smul_apply, mul_assoc], by simp [Pi.smul_apply, mul_assoc]⟩

theorem quatMatMap_def (a b c d : ℍ[ℝ]) (v : Fin 2 → ℍ[ℝ]) :
    quatMatMap a b c d v = ![a * v 0 + b * v 1, c * v 0 + d * v 1] := by rfl

@[simp, grind =] theorem quatMatMap_apply_zero (a b c d : ℍ[ℝ]) (v : Fin 2 → ℍ[ℝ]) :
    quatMatMap a b c d v 0 = a * v 0 + b * v 1 := by rfl

@[simp, grind =] theorem quatMatMap_apply_one (a b c d : ℍ[ℝ]) (v : Fin 2 → ℍ[ℝ]) :
    quatMatMap a b c d v 1 = c * v 0 + d * v 1 := by rfl

/-- Composition of left $2 \times 2$ quaternion matrix maps follows standard matrix
multiplication. -/
theorem quatMatMap_comp (a₂ b₂ c₂ d₂ a₁ b₁ c₁ d₁ : ℍ[ℝ]) :
    (quatMatMap a₂ b₂ c₂ d₂).comp (quatMatMap a₁ b₁ c₁ d₁) =
      quatMatMap (a₂ * a₁ + b₂ * c₁) (a₂ * b₁ + b₂ * d₁)
        (c₂ * a₁ + d₂ * c₁) (c₂ * b₁ + d₂ * d₁) :=
  LinearMap.ext fun v ↦ funext <| Fin.forall_fin_two.2
    ⟨by simp only [LinearMap.comp_apply, quatMatMap_apply_zero, quatMatMap_apply_one,
          mul_add, add_mul, mul_assoc]; abel,
     by simp only [LinearMap.comp_apply, quatMatMap_apply_zero, quatMatMap_apply_one,
          mul_add, add_mul, mul_assoc]; abel⟩

@[simp] theorem quatMatMap_id : quatMatMap 1 0 0 1 = LinearMap.id :=
  LinearMap.ext fun v ↦ funext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩

/-- Right-$\mathbb{H}$-linear automorphism of $\mathbb{H}^2$ induced by mutually inverse
$2 \times 2$ quaternion matrices. -/
def quatMatEquiv (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℍ[ℝ])
    (h00 : a₂ * a₁ + b₂ * c₁ = 1) (h01 : a₂ * b₁ + b₂ * d₁ = 0)
    (h10 : c₂ * a₁ + d₂ * c₁ = 0) (h11 : c₂ * b₁ + d₂ * d₁ = 1)
    (g00 : a₁ * a₂ + b₁ * c₂ = 1) (g01 : a₁ * b₂ + b₁ * d₂ = 0)
    (g10 : c₁ * a₂ + d₁ * c₂ = 0) (g11 : c₁ * b₂ + d₁ * d₂ = 1) :
    (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  LinearEquiv.ofLinearMap (quatMatMap a₁ b₁ c₁ d₁) (quatMatMap a₂ b₂ c₂ d₂)
    (by rw [quatMatMap_comp, g00, g01, g10, g11, quatMatMap_id])
    (by rw [quatMatMap_comp, h00, h01, h10, h11, quatMatMap_id])

@[simp] theorem quatMatEquiv_apply (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℍ[ℝ])
    (h00 : a₂ * a₁ + b₂ * c₁ = 1) (h01 : a₂ * b₁ + b₂ * d₁ = 0)
    (h10 : c₂ * a₁ + d₂ * c₁ = 0) (h11 : c₂ * b₁ + d₂ * d₁ = 1)
    (g00 : a₁ * a₂ + b₁ * c₂ = 1) (g01 : a₁ * b₂ + b₁ * d₂ = 0)
    (g10 : c₁ * a₂ + d₁ * c₂ = 0) (g11 : c₁ * b₂ + d₁ * d₂ = 1) (v : Fin 2 → ℍ[ℝ]) :
    quatMatEquiv a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h00 h01 h10 h11 g00 g01 g10 g11 v =
      ![a₁ * v 0 + b₁ * v 1, c₁ * v 0 + d₁ * v 1] := by rfl

/-- Diagonal right-$\mathbb{H}$-linear automorphism $(v_0, v_1)^T \mapsto (a v_0, b v_1)^T$ for
nonzero quaternions $a, b \neq 0$. -/
def quatDiagEquiv {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  quatMatEquiv a 0 0 b a⁻¹ 0 0 b⁻¹
    (by simp [inv_mul_cancel₀ ha]) (by simp) (by simp) (by simp [inv_mul_cancel₀ hb])
    (by simp [mul_inv_cancel₀ ha]) (by simp) (by simp) (by simp [mul_inv_cancel₀ hb])

@[simp] theorem quatDiagEquiv_apply {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0)
    (v : Fin 2 → ℍ[ℝ]) : quatDiagEquiv ha hb v = ![a * v 0, b * v 1] :=
  funext <| Fin.forall_fin_two.2 ⟨by simp [quatDiagEquiv], by simp [quatDiagEquiv]⟩

/-- The quaternionic projective line $\mathbb{HP}^1 = \mathbb{P}(\mathbb{H}^2)$, realized as the
projectivization of the right $\mathbb{H}$-module $\mathrm{Fin}\,2 \to \mathbb{H}$. -/
abbrev QuatProjLine : Type := ℙ ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])

/-- The standard homogeneous basis vector $e = (1, 0)^T \in \mathbb{H}^2$ representing $\infty$. -/
def eVec : Fin 2 → ℍ[ℝ] := ![1, 0]
theorem eVec_def : eVec = ![1, 0] := by rfl
@[simp, grind =] theorem eVec_zero : eVec 0 = 1 := by rfl
@[simp, grind =] theorem eVec_one : eVec 1 = 0 := by rfl
@[simp] theorem eVec_ne_zero : eVec ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
@[simp, grind =] theorem eVec_op_smul (q : ℍ[ℝ]) : eVec <• q = ![q, 0] :=
  funext <| Fin.forall_fin_two.2 ⟨by simp [eVec_def], by simp [eVec_def]⟩

/-- The standard affine lift $\psi(x) = (x, 1)^T \in \mathbb{H}^2$ of $x \in \mathbb{H}$. -/
def affineLift (x : ℍ[ℝ]) : Fin 2 → ℍ[ℝ] := ![x, 1]
theorem affineLift_def (x : ℍ[ℝ]) : affineLift x = ![x, 1] := by rfl
@[simp, grind =] theorem affineLift_zero (x : ℍ[ℝ]) : affineLift x 0 = x := by rfl
@[simp, grind =] theorem affineLift_one (x : ℍ[ℝ]) : affineLift x 1 = 1 := by rfl
@[simp] theorem affineLift_ne_zero (x : ℍ[ℝ]) : affineLift x ≠ 0 := fun h ↦
  one_ne_zero (congrFun h 1)
@[simp, grind =] theorem affineLift_inj {x y : ℍ[ℝ]} : affineLift x = affineLift y ↔ x = y :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ h ▸ rfl⟩
@[simp, grind =] theorem affineLift_op_smul (x q : ℍ[ℝ]) : affineLift x <• q = ![x * q, q] :=
  funext <| Fin.forall_fin_two.2 ⟨by simp [affineLift_def], by simp [affineLift_def]⟩

/-- The right-$\mathbb{H}$-linear gauge automorphism $\mathcal{G}(x) = (e \ \psi(x))$ on
$\mathbb{H}^2$. -/
def curveGauge (x : ℍ[ℝ]) : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  quatMatEquiv 1 x 0 1 1 (-x) 0 1
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
theorem curveGauge_def (x : ℍ[ℝ]) (v : Fin 2 → ℍ[ℝ]) :
    curveGauge x v = ![v 0 + x * v 1, v 1] :=
  funext <| Fin.forall_fin_two.2 ⟨by simp [curveGauge], by simp [curveGauge]⟩
@[simp, grind =] theorem curveGauge_apply_zero (x : ℍ[ℝ]) (v : Fin 2 → ℍ[ℝ]) :
    curveGauge x v 0 = v 0 + x * v 1 := by simp [curveGauge_def]
@[simp, grind =] theorem curveGauge_apply_one (x : ℍ[ℝ]) (v : Fin 2 → ℍ[ℝ]) :
    curveGauge x v 1 = v 1 := by simp [curveGauge_def]
@[simp, grind =] theorem curveGauge_symm_apply_zero (x : ℍ[ℝ]) (w : Fin 2 → ℍ[ℝ]) :
    (curveGauge x).symm w 0 = w 0 - x * w 1 := by
  simp [curveGauge, quatMatEquiv, quatMatMap, sub_eq_add_neg]
@[simp, grind =] theorem curveGauge_symm_apply_one (x : ℍ[ℝ]) (w : Fin 2 → ℍ[ℝ]) :
    (curveGauge x).symm w 1 = w 1 := by simp [curveGauge, quatMatEquiv, quatMatMap]
/-- The inverse of `curveGauge x` is `curveGauge (-x)`. -/
theorem curveGauge_symm_eq_neg (x : ℍ[ℝ]) : (curveGauge x).symm = curveGauge (-x) :=
  LinearEquiv.ext fun v ↦ funext <| Fin.forall_fin_two.2 ⟨by simp [sub_eq_add_neg], by simp⟩
/-- Composition law $\mathcal{G}(y) \circ \mathcal{G}(x) = \mathcal{G}(y + x)$. -/
theorem curveGauge_trans (x y : ℍ[ℝ]) :
    (curveGauge x).trans (curveGauge y) = curveGauge (y + x) :=
  LinearEquiv.ext fun v ↦ funext <| Fin.forall_fin_two.2
    ⟨by simp only [LinearEquiv.trans_apply, curveGauge_apply_zero, curveGauge_apply_one, add_mul]
        abel, by simp⟩
/-- `curveGauge x` expands $(\alpha, \beta)^T$ as $e \alpha + \psi(x) \beta$. -/
theorem curveGauge_pair_eq_linearComb (x α β : ℍ[ℝ]) :
    curveGauge x ![α, β] = eVec <• α + affineLift x <• β :=
  funext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩
@[simp, grind =] theorem curveGauge_eVec (x : ℍ[ℝ]) : curveGauge x eVec = eVec :=
  funext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩
/-- For $\beta \neq 0$, $\mathcal{G}(x)(\alpha, \beta)^T = \psi(x + \alpha \beta^{-1}) \beta$. -/
theorem curveGauge_pair_of_ne_zero (x α : ℍ[ℝ]) {β : ℍ[ℝ]} (hβ : β ≠ 0) :
    curveGauge x ![α, β] = affineLift (x + α * β⁻¹) <• β :=
  funext <| Fin.forall_fin_two.2 ⟨by simp [mul_assoc, inv_mul_cancel₀ hβ, add_comm], by simp⟩

/-- The affine chart embedding $\mathbb{H} \hookrightarrow \mathbb{HP}^1$ sending
$x \mapsto [x : 1] = \psi(x)\mathbb{H}$. -/
def affineChartPt (x : ℍ[ℝ]) : QuatProjLine :=
  Projectivization.mk ℍ[ℝ]ᵐᵒᵖ (affineLift x) (affineLift_ne_zero x)
theorem affineChartPt_def (x : ℍ[ℝ]) :
    affineChartPt x = Projectivization.mk ℍ[ℝ]ᵐᵒᵖ (affineLift x) (affineLift_ne_zero x) := by rfl
/-- The point at infinity $\infty = [1 : 0] = e\mathbb{H} \in \mathbb{HP}^1$. -/
def inftyPt : QuatProjLine := Projectivization.mk ℍ[ℝ]ᵐᵒᵖ eVec eVec_ne_zero
theorem inftyPt_def : inftyPt = Projectivization.mk ℍ[ℝ]ᵐᵒᵖ eVec eVec_ne_zero := by rfl
@[simp] theorem submodule_affineChartPt (x : ℍ[ℝ]) :
    (affineChartPt x).submodule = Submodule.span ℍ[ℝ]ᵐᵒᵖ {affineLift x} := by rfl
@[simp] theorem submodule_inftyPt :
    inftyPt.submodule = Submodule.span ℍ[ℝ]ᵐᵒᵖ {eVec} := by rfl

/-- A homogeneous vector $v \neq 0$ projects to `affineChartPt x` iff $v_1 \neq 0$ and
$v_0 v_1^{-1} = x$. -/
theorem mk_eq_affineChartPt_iff {v : Fin 2 → ℍ[ℝ]} (hv : v ≠ 0) (x : ℍ[ℝ]) :
    Projectivization.mk ℍ[ℝ]ᵐᵒᵖ v hv = affineChartPt x ↔ v 1 ≠ 0 ∧ v 0 * (v 1)⁻¹ = x := by
  rw [affineChartPt_def, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have h1 : v 1 = a.unop := by simpa [Pi.smul_apply] using (congrFun ha 1).symm
    have h0 : v 0 = x * a.unop := by simpa [Pi.smul_apply] using (congrFun ha 0).symm
    have hv1 : v 1 ≠ 0 := fun hz ↦ hv (funext <| Fin.forall_fin_two.2
      ⟨by simp [h0, ← h1, hz], hz⟩)
    exact ⟨hv1, by rw [h0, ← h1, mul_assoc, mul_inv_cancel₀ hv1, mul_one]⟩
  · rintro ⟨hv1, hx⟩
    exact ⟨op (v 1), funext <| Fin.forall_fin_two.2
      ⟨by simp [Pi.smul_apply, ← hx, mul_assoc, inv_mul_cancel₀ hv1], by simp [Pi.smul_apply]⟩⟩

/-- `affineChartPt` is injective. -/
theorem affineChartPt_injective : Function.Injective affineChartPt := fun x y h ↦ by
  simpa using ((mk_eq_affineChartPt_iff (affineLift_ne_zero x) y).1 h).2
@[simp, grind =] theorem affineChartPt_inj {x y : ℍ[ℝ]} :
    affineChartPt x = affineChartPt y ↔ x = y := affineChartPt_injective.eq_iff

/-- A homogeneous vector $v \neq 0$ projects to `inftyPt` iff $v_1 = 0$. -/
theorem mk_eq_inftyPt_iff {v : Fin 2 → ℍ[ℝ]} (hv : v ≠ 0) :
    Projectivization.mk ℍ[ℝ]ᵐᵒᵖ v hv = inftyPt ↔ v 1 = 0 := by
  rw [inftyPt_def, Projectivization.mk_eq_mk_iff']
  refine ⟨fun ⟨a, ha⟩ ↦ by simpa [Pi.smul_apply] using (congrFun ha 1).symm, fun hv1 ↦ ?_⟩
  exact ⟨op (v 0), funext <| Fin.forall_fin_two.2
    ⟨by simp [Pi.smul_apply], by simp [Pi.smul_apply, hv1]⟩⟩

@[simp] theorem affineChartPt_ne_inftyPt (x : ℍ[ℝ]) : affineChartPt x ≠ inftyPt := by
  rw [affineChartPt_def, ne_eq, mk_eq_inftyPt_iff (affineLift_ne_zero x)]; exact one_ne_zero
@[simp] theorem inftyPt_ne_affineChartPt (x : ℍ[ℝ]) : inftyPt ≠ affineChartPt x :=
  (affineChartPt_ne_inftyPt x).symm

/-- Projective action of a right-$\mathbb{H}$-linear automorphism fixing $\infty$ when $(g e)_1 =
0$. -/
theorem smul_inftyPt_of_eq_zero (g : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]))
    (h1 : g eVec 1 = 0) : g • inftyPt = inftyPt := by
  rw [inftyPt_def, Projectivization.smul_mk]; exact (mk_eq_inftyPt_iff _).2 h1
/-- Projective action of a right-$\mathbb{H}$-linear automorphism sending $\infty$ into the affine
chart when $(g e)_1 \neq 0$. -/
theorem smul_inftyPt_of_ne_zero (g : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]))
    (h1 : g eVec 1 ≠ 0) : g • inftyPt = affineChartPt (g eVec 0 * (g eVec 1)⁻¹) := by
  rw [inftyPt_def, Projectivization.smul_mk]; exact (mk_eq_affineChartPt_iff _ _).2 ⟨h1, rfl⟩
/-- Projective action of a right-$\mathbb{H}$-linear automorphism on `affineChartPt x` when
$(g \psi(x))_1 \neq 0$. -/
theorem smul_affineChartPt_of_ne_zero (g : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]))
    (x : ℍ[ℝ]) (h1 : g (affineLift x) 1 ≠ 0) :
    g • affineChartPt x = affineChartPt (g (affineLift x) 0 * (g (affineLift x) 1)⁻¹) := by
  rw [affineChartPt_def, Projectivization.smul_mk]; exact (mk_eq_affineChartPt_iff _ _).2 ⟨h1, rfl⟩
/-- Projective action of a right-$\mathbb{H}$-linear automorphism sending `affineChartPt x` to
$\infty$ when $(g \psi(x))_1 = 0$. -/
theorem smul_affineChartPt_of_eq_zero (g : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]))
    (x : ℍ[ℝ]) (h1 : g (affineLift x) 1 = 0) : g • affineChartPt x = inftyPt := by
  rw [affineChartPt_def, Projectivization.smul_mk]; exact (mk_eq_inftyPt_iff _).2 h1
/-- Diagonal automorphisms fix $\infty \in \mathbb{HP}^1$. -/
theorem quatDiagEquiv_smul_inftyPt {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) :
    quatDiagEquiv ha hb • inftyPt = inftyPt := smul_inftyPt_of_eq_zero _ (by simp)
/-- Diagonal automorphisms act on affine chart points by $x \mapsto a x b^{-1}$. -/
theorem quatDiagEquiv_smul_affineChartPt {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) (x : ℍ[ℝ]) :
    quatDiagEquiv ha hb • affineChartPt x = affineChartPt (a * x * b⁻¹) := by
  rw [smul_affineChartPt_of_ne_zero _ x (by simp [hb])]; simp

@[simp, grind =] theorem curveGauge_smul_inftyPt (x : ℍ[ℝ]) : curveGauge x • inftyPt = inftyPt :=
  smul_inftyPt_of_eq_zero _ (by simp)
@[simp, grind =] theorem curveGauge_smul_affineChartPt (x y : ℍ[ℝ]) :
    curveGauge x • affineChartPt y = affineChartPt (y + x) := by
  rw [smul_affineChartPt_of_ne_zero _ y (by simp)]; simp
/-- Projective action of `curveGauge x` on a section $(\alpha, \beta)^T$ with $\beta \neq 0$. -/
theorem curveGauge_smul_mk_of_ne_zero (x α : ℍ[ℝ]) {β : ℍ[ℝ]} (hβ : β ≠ 0)
    (hφ : (![α, β] : Fin 2 → ℍ[ℝ]) ≠ 0) :
    curveGauge x • Projectivization.mk ℍ[ℝ]ᵐᵒᵖ ![α, β] hφ = affineChartPt (x + α * β⁻¹) := by
  rw [Projectivization.smul_mk, mk_eq_affineChartPt_iff]
  refine ⟨by simpa [LinearEquiv.smul_def] using hβ, ?_⟩
  simp only [LinearEquiv.smul_def, curveGauge_apply_zero, curveGauge_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_mul, mul_assoc, mul_inv_cancel₀ hβ, mul_one, add_comm]

/-- Every point of $\mathbb{HP}^1$ is either $\infty$ or `affineChartPt x` for some
$x \in \mathbb{H}$. -/
theorem eq_inftyPt_or_exists_affineChartPt (p : QuatProjLine) :
    p = inftyPt ∨ ∃ x : ℍ[ℝ], p = affineChartPt x := by
  induction p using Projectivization.ind with
  | h v hv =>
    by_cases hv1 : v 1 = 0
    · exact Or.inl ((mk_eq_inftyPt_iff hv).2 hv1)
    · exact Or.inr ⟨v 0 * (v 1)⁻¹, (mk_eq_affineChartPt_iff hv _).2 ⟨hv1, rfl⟩⟩

private def toOnePointAux (v : {v : Fin 2 → ℍ[ℝ] // v ≠ 0}) : OnePoint ℍ[ℝ] := by
  classical exact if v.1 1 = 0 then ∞ else (v.1 0 * (v.1 1)⁻¹ : ℍ[ℝ])
private lemma toOnePointAux_eVec : toOnePointAux ⟨eVec, eVec_ne_zero⟩ = ∞ := by simp [toOnePointAux]
private lemma toOnePointAux_affineLift (x : ℍ[ℝ]) :
    toOnePointAux ⟨affineLift x, affineLift_ne_zero x⟩ = (x : OnePoint ℍ[ℝ]) := by
  simp [toOnePointAux]
private lemma toOnePointAux_smul (a b : {v : Fin 2 → ℍ[ℝ] // v ≠ 0}) (t : ℍ[ℝ]ᵐᵒᵖ)
    (hab : a.1 = t • b.1) : toOnePointAux a = toOnePointAux b := by
  classical
  have ht : t.unop ≠ 0 := fun hz ↦ a.2 (by
    have ht0 : t = 0 := MulOpposite.unop_injective hz; simp [hab, ht0])
  have ha0 : a.1 0 = b.1 0 * t.unop := by simpa [Pi.smul_apply] using congrFun hab 0
  have ha1 : a.1 1 = b.1 1 * t.unop := by simpa [Pi.smul_apply] using congrFun hab 1
  have h1_iff : a.1 1 = 0 ↔ b.1 1 = 0 := by simp [ha1, ht]
  by_cases hb1 : b.1 1 = 0
  · simp [toOnePointAux, hb1, h1_iff.2 hb1]
  · simp only [toOnePointAux, mt h1_iff.1 hb1, hb1, ↓reduceIte, OnePoint.coe_eq_coe]
    rw [ha0, ha1, mul_inv_rev, ← mul_assoc, mul_assoc (b.1 0), mul_inv_cancel₀ ht, mul_one]

/-- Explicit equivalence identifying $\mathbb{HP}^1$ with $\mathbb{H} \cup \{\infty\}$ via
`affineChartPt x ↦ x` and `inftyPt ↦ ∞`. -/
def quatProjLineEquivOnePoint : QuatProjLine ≃ OnePoint ℍ[ℝ] where
  toFun := Projectivization.lift toOnePointAux toOnePointAux_smul
  invFun z := OnePoint.rec inftyPt affineChartPt z
  left_inv p := by
    rcases eq_inftyPt_or_exists_affineChartPt p with rfl | ⟨x, rfl⟩
    · rw [inftyPt_def, Projectivization.lift_mk, toOnePointAux_eVec]; rfl
    · rw [affineChartPt_def, Projectivization.lift_mk, toOnePointAux_affineLift]; rfl
  right_inv z := by
    cases z using OnePoint.rec with
    | infty =>
      exact (Projectivization.lift_mk toOnePointAux toOnePointAux_smul _ _).trans toOnePointAux_eVec
    | coe x =>
      exact (Projectivization.lift_mk toOnePointAux toOnePointAux_smul _ _).trans
        (toOnePointAux_affineLift x)

@[simp, grind =] theorem quatProjLineEquivOnePoint_affineChartPt (x : ℍ[ℝ]) :
    quatProjLineEquivOnePoint (affineChartPt x) = (x : OnePoint ℍ[ℝ]) :=
  (Projectivization.lift_mk toOnePointAux toOnePointAux_smul _ _).trans (toOnePointAux_affineLift x)
@[simp, grind =] theorem quatProjLineEquivOnePoint_inftyPt :
    quatProjLineEquivOnePoint inftyPt = ∞ :=
  (Projectivization.lift_mk toOnePointAux toOnePointAux_smul _ _).trans toOnePointAux_eVec
@[simp, grind =] theorem quatProjLineEquivOnePoint_symm_coe (x : ℍ[ℝ]) :
    quatProjLineEquivOnePoint.symm (x : OnePoint ℍ[ℝ]) = affineChartPt x := by rfl
@[simp, grind =] theorem quatProjLineEquivOnePoint_symm_infty :
    quatProjLineEquivOnePoint.symm ∞ = inftyPt := by rfl

/-- Bridge equivalence between `QuatProjLine` and `TauCeti.QuaternionicProjectiveSpace 1`
matching inhomogeneous quaternionic coordinates. -/
def quatProjLineEquivTauCeti : QuatProjLine ≃ TauCeti.QuaternionicProjectiveSpace 1 :=
  quatProjLineEquivOnePoint.trans
    TauCeti.QuaternionicProjectiveSpace.homeomorphOnePoint.symm.toEquiv
theorem quatProjLineEquivTauCeti_def :
    quatProjLineEquivTauCeti = quatProjLineEquivOnePoint.trans
      TauCeti.QuaternionicProjectiveSpace.homeomorphOnePoint.symm.toEquiv := by rfl
@[simp, grind =] theorem quatProjLineEquivTauCeti_affineChartPt (x : ℍ[ℝ]) :
    quatProjLineEquivTauCeti (affineChartPt x) =
      TauCeti.QuaternionicProjectiveSpace.affineParam 0 (fun _ ↦ x) := by
  simp [quatProjLineEquivTauCeti]
@[simp, grind =] theorem quatProjLineEquivTauCeti_inftyPt :
    quatProjLineEquivTauCeti inftyPt = TauCeti.QuaternionicProjectiveSpace.affineParam 1 0 := by
  simp [quatProjLineEquivTauCeti]

/-- Bridge equivalence between `QuatProjLine` and the unit $4$-sphere $S^4 \subseteq \mathbb{R}^5$
via the quaternionic Hopf stereographic homeomorphism. -/
def quatProjLineEquivSphere4 : QuatProjLine ≃ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
  quatProjLineEquivTauCeti.trans TauCeti.QuaternionicProjectiveSpace.hopfHomeomorphSphere4.toEquiv
theorem quatProjLineEquivSphere4_def :
    quatProjLineEquivSphere4 = quatProjLineEquivTauCeti.trans
      TauCeti.QuaternionicProjectiveSpace.hopfHomeomorphSphere4.toEquiv := by rfl
@[simp, grind =] theorem quatProjLineEquivSphere4_inftyPt_coe :
    (quatProjLineEquivSphere4 inftyPt : EuclideanSpace ℝ (Fin 5)) = !₂[-1, 0, 0, 0, 0] := by
  simp [quatProjLineEquivSphere4]

/-- Right-$\mathbb{H}$-linear projection onto $L_x = \psi(x)\mathbb{H}$ along
$L_y = \psi(y)\mathbb{H}$ associated to $\mathbb{H}^2 = L_x \oplus L_y$ for $x \neq y$. -/
def lineProj (x y : ℍ[ℝ]) : (Fin 2 → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) where
  toFun v := affineLift x <• ((x - y)⁻¹ * (v 0 - y * v 1))
  map_add' u v := by
    have hsub : u 0 + v 0 - y * (u 1 + v 1) = (u 0 - y * u 1) + (v 0 - y * v 1) := by
      rw [mul_add]; abel
    simp only [Pi.add_apply]; rw [hsub, mul_add]
    exact funext <| Fin.forall_fin_two.2 ⟨by simp [mul_add], by simp⟩
  map_smul' c v := by
    have hsub : v 0 * c.unop - y * (v 1 * c.unop) = (v 0 - y * v 1) * c.unop := by
      rw [sub_mul, mul_assoc]
    exact funext <| Fin.forall_fin_two.2
      ⟨by simp [Pi.smul_apply, hsub, mul_assoc], by simp [Pi.smul_apply, hsub, mul_assoc]⟩

theorem lineProj_def (x y : ℍ[ℝ]) (v : Fin 2 → ℍ[ℝ]) :
    lineProj x y v = affineLift x <• ((x - y)⁻¹ * (v 0 - y * v 1)) := by rfl
/-- Explicit formula for evaluation of `lineProj x y` on $v \in \mathbb{H}^2$. -/
@[grind =] theorem lineProj_apply (x y : ℍ[ℝ]) (v : Fin 2 → ℍ[ℝ]) :
    lineProj x y v = affineLift x <• ((x - y)⁻¹ * (v 0 - y * v 1)) := by rfl
/-- For $x \neq y$, `lineProj x y` fixes `affineLift x`. -/
theorem lineProj_affineLift_self {x y : ℍ[ℝ]} (hxy : x ≠ y) :
    lineProj x y (affineLift x) = affineLift x := by
  rw [lineProj_apply, affineLift_zero, affineLift_one, mul_one,
    inv_mul_cancel₀ (sub_ne_zero.2 hxy)]
  exact funext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩
@[simp, grind =] theorem lineProj_affineLift_other (x y : ℍ[ℝ]) :
    lineProj x y (affineLift y) = 0 := by simp [lineProj_apply]
/-- For $x \neq y$, `lineProj x y + lineProj y x = id` on $\mathbb{H}^2$. -/
theorem lineProj_add_lineProj {x y : ℍ[ℝ]} (hxy : x ≠ y) :
    lineProj x y + lineProj y x = LinearMap.id := by
  have hd : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hinv_yx : (y - x)⁻¹ = -(x - y)⁻¹ := by rw [← neg_sub, inv_neg]
  refine LinearMap.ext fun v ↦ funext <| Fin.forall_fin_two.2 ?_
  set p : ℍ[ℝ] := (x - y)⁻¹ * (v 0 - y * v 1)
  set q : ℍ[ℝ] := (y - x)⁻¹ * (v 0 - x * v 1)
  have hpq : p + q = v 1 := by
    have hq' : q = (x - y)⁻¹ * (x * v 1 - v 0) := by
      simp only [q, hinv_yx, neg_mul, ← mul_neg, neg_sub]
    calc p + q = (x - y)⁻¹ * ((v 0 - y * v 1) + (x * v 1 - v 0)) := by rw [hq', ← mul_add]
      _ = (x - y)⁻¹ * ((x - y) * v 1) := by congr 1; rw [sub_mul]; abel
      _ = v 1 := inv_mul_cancel_left₀ hd (v 1)
  refine ⟨?_, by simpa [lineProj_apply] using hpq⟩
  change x * p + y * q = v 0
  calc x * p + y * q = (x - y) * p + y * (p + q) := by rw [sub_mul, mul_add]; abel
    _ = (v 0 - y * v 1) + y * v 1 := by rw [mul_inv_cancel_left₀ hd (v 0 - y * v 1), hpq]
    _ = v 0 := sub_add_cancel _ _
@[simp] theorem lineProj_idem (x y : ℍ[ℝ]) :
    (lineProj x y).comp (lineProj x y) = lineProj x y := by
  by_cases hxy : x = y
  · subst hxy; exact LinearMap.ext fun v ↦ funext <| Fin.forall_fin_two.2
      ⟨by simp [lineProj], by simp [lineProj]⟩
  · refine LinearMap.ext fun v ↦ ?_; simp only [LinearMap.comp_apply]
    have h := (lineProj x y).map_smul (op ((x - y)⁻¹ * (v 0 - y * v 1))) (affineLift x)
    simpa only [lineProj_apply x y v, lineProj_affineLift_self hxy] using h
@[simp] theorem lineProj_comp_other (x y : ℍ[ℝ]) :
    (lineProj x y).comp (lineProj y x) = 0 := by
  refine LinearMap.ext fun v ↦ ?_; simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  have h := (lineProj x y).map_smul (op ((y - x)⁻¹ * (v 0 - x * v 1))) (affineLift y)
  simpa only [lineProj_apply y x v, lineProj_affineLift_other, smul_zero] using h
/-- For $x \neq y$, the range of `lineProj x y` is $L_x = \psi(x)\mathbb{H}$. -/
theorem range_lineProj {x y : ℍ[ℝ]} (hxy : x ≠ y) :
    LinearMap.range (lineProj x y) = (affineChartPt x).submodule := by
  rw [submodule_affineChartPt]; refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩; rw [lineProj_apply]
    exact Submodule.smul_mem _ (op _) (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]; exact ⟨affineLift x, lineProj_affineLift_self hxy⟩
/-- For $x \neq y$, the kernel of `lineProj x y` is $L_y = \psi(y)\mathbb{H}$. -/
theorem ker_lineProj {x y : ℍ[ℝ]} (hxy : x ≠ y) :
    LinearMap.ker (lineProj x y) = (affineChartPt y).submodule := by
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · rw [LinearMap.mem_ker] at hv
    have hid := LinearMap.congr_fun (lineProj_add_lineProj hxy) v
    simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, hv, zero_add] at hid
    rw [← range_lineProj hxy.symm]; exact ⟨v, hid⟩
  · rw [submodule_affineChartPt, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact lineProj_affineLift_other x y

end Papers.arxiv_2307_02649
