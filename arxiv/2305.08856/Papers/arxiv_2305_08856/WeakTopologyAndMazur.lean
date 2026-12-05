module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Benítez-Babilonia, R. Felipe, L. Rubio,
   "Some results of fixed point of non-expansive mappings on asymmetric spaces",
   arXiv:2305.08856, https://arxiv.org/abs/2305.08856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_08856/README.md.
-/

public import Papers.arxiv_2305_08856.AsymmetricNormedSpaces
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Combination

/-!
# Section 3.1: Weak Topology in Asymmetric Normed Spaces and Mazur's Theorem

This module formalizes Subsection 3.1 (`main.tex:359–426`) of L. Benítez-Babilonia, R. Felipe, and
L. Rubio, *Some results of fixed point of non-expansive mappings on asymmetric spaces*
(`arXiv:2305.08856v1`) on top of `Metric.AsymmetricNorm` and `AsymmetricNormedSpaces`:

- Conjugate asymmetric norm `conjAsymmetricNorm`, asymmetric dual `IsAsymmetricDual` /
  `AsymmetricDual`, and boundedness characterization (`main.tex:363–367`).
- Weak forward and backward topologies `weakForwardTopology`, `weakBackwardTopology`, topological
  basis `weakForwardBasis`, and weak open/closed/compact predicates (`main.tex:369–381`, `425`).
- Weak $f$-convergence `WeaklyForwardConvergesTo` and equivalence with $\tau_w^f$-convergence
  (`main.tex:383–392`).
- Hahn-Banach separation `exists_asymmetricDual_sep_of_disjoint_forwardOpenBall`.
- **Theorem 3.9** (`\label{Mazur}`, `main.tex:395–423`): Counterexample to the literal backward
  conclusion (`not_mazur_backward_in_general`, `not_forall_mazur_backward`), sharp forward Mazur
  theorem, and backward Mazur theorem under $f$-convergence $\Rightarrow$ $b$-convergence.
- Weak closedness of $f$-closed convex sets, $T_2$ separation of $\tau_w^f$ under $f \Rightarrow b$,
  and weak compactness of $f$-closed convex subsets.
-/

public section

noncomputable section

open Filter Function Set Topology TopologicalSpace PaperLib

namespace Papers.arxiv_2305_08856

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-! ### Conjugate asymmetric norm and asymmetric topological dual $X^*$ -/

/-- The conjugate asymmetric norm $\bar{p}(x) = p(-x)$ associated with an asymmetric norm $p$. -/
def conjAsymmetricNorm (p : Metric.AsymmetricNorm X) : Metric.AsymmetricNorm X where
  toFun x := p (-x)
  nonneg' x := p.nonneg (-x)
  eq_zero_of_eq_zero' x h1 h2 := by rw [neg_neg] at h2; exact p.eq_zero_of_eq_zero h2 h1
  smul_nonneg' r hr x := by rw [← smul_neg, p.map_smul_of_nonneg hr]
  add_le' x y := by rw [neg_add]; exact p.map_add_le (-x) (-y)

@[simp] theorem conjAsymmetricNorm_apply (p : Metric.AsymmetricNorm X) (x : X) :
    conjAsymmetricNorm p x = p (-x) := by rfl

@[simp] theorem conjAsymmetricNorm_quasiMetric (p : Metric.AsymmetricNorm X) :
    (conjAsymmetricNorm p).quasiMetric = QuasiUniformity.dualPremetric p.quasiMetric := by
  ext x y; simp [Metric.AsymmetricNorm.quasiMetric_apply, QuasiUniformity.dualPremetric_apply]

/-- A real linear functional $\varphi : X \to \mathbb{R}$ belongs to the asymmetric topological
dual $X^*$ (`main.tex:363–367`) if it is $(f, f)$-continuous into $(\mathbb{R}, \|\cdot|_u)$. -/
def IsAsymmetricDual (p : Metric.AsymmetricNorm X) (φ : X →ₗ[ℝ] ℝ) : Prop :=
  IsForwardForwardContinuous p.quasiMetric Metric.upperQuasiMetric φ
theorem isAsymmetricDual_def (p : Metric.AsymmetricNorm X) (φ : X →ₗ[ℝ] ℝ) :
    IsAsymmetricDual p φ =
      IsForwardForwardContinuous p.quasiMetric Metric.upperQuasiMetric φ := by rfl
@[simp] theorem isAsymmetricDual_iff {p : Metric.AsymmetricNorm X} {φ : X →ₗ[ℝ] ℝ} :
    IsAsymmetricDual p φ ↔
      IsForwardForwardContinuous p.quasiMetric Metric.upperQuasiMetric φ := by exact Iff.rfl

/-- The asymmetric topological dual $X^*$ of $(X, \|\cdot|)$ (`main.tex:363–367`). -/
def AsymmetricDual (p : Metric.AsymmetricNorm X) : Set (X →ₗ[ℝ] ℝ) := {φ | IsAsymmetricDual p φ}
theorem asymmetricDual_def (p : Metric.AsymmetricNorm X) :
    AsymmetricDual p = {φ | IsAsymmetricDual p φ} := by rfl
@[simp] theorem mem_asymmetricDual {p : Metric.AsymmetricNorm X} {φ : X →ₗ[ℝ] ℝ} :
    φ ∈ AsymmetricDual p ↔ IsAsymmetricDual p φ := by exact Iff.rfl

/-- Characterization of $X^*$: $\varphi \in X^*$ if and only if there exists $C \ge 0$ with
$\varphi(z) \le C \, p(z)$ for all $z \in X$. -/
theorem isAsymmetricDual_iff_exists_bound {p : Metric.AsymmetricNorm X} {φ : X →ₗ[ℝ] ℝ} :
    IsAsymmetricDual p φ ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ z : X, φ z ≤ C * p z := by
  rw [isAsymmetricDual_iff, isForwardForwardContinuous_iff_seq]
  constructor
  · intro hφ
    by_contra! h
    choose z hz using fun n : ℕ ↦ h ((n : ℝ) + 1) (by positivity)
    have hφpos : ∀ n : ℕ, 0 < φ (z n) := fun n ↦
      lt_of_le_of_lt (mul_nonneg (by positivity) (p.nonneg (z n))) (hz n)
    let y : ℕ → X := fun n ↦ (φ (z n))⁻¹ • z n
    have hyf : ForwardConvergesTo p.quasiMetric y 0 := by
      rw [forwardConvergesTo_iff_forall_pos]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      change p (y n - 0) < ε
      rw [sub_zero, p.map_smul_of_nonneg (inv_nonneg.mpr (hφpos n).le)]
      have hlt : (φ (z n))⁻¹ * p (z n) < 1 / ((n : ℝ) + 1) := by
        rw [inv_mul_lt_iff₀ (hφpos n), mul_one_div, lt_div_iff₀ (by positivity), mul_comm]
        exact hz n
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      linarith
    obtain ⟨N, hN⟩ := forwardConvergesTo_iff_forall_pos.mp (hφ y 0 hyf) (1 / 2) (by norm_num)
    have hlt := hN N le_rfl
    have hval : φ (y N) = 1 := by simp [y, map_smul, inv_mul_cancel₀ (hφpos N).ne']
    simp only [Function.comp_apply, hval, map_zero, Metric.upperQuasiMetric_apply, sub_zero] at hlt
    norm_num at hlt
  · rintro ⟨C, hC, hle⟩ x x₀ hx
    rw [forwardConvergesTo_iff_forall_pos] at hx ⊢
    intro ε hε
    have hC1 : 0 < C + 1 := by linarith
    obtain ⟨N, hN⟩ := hx (ε / (C + 1)) (div_pos hε hC1)
    refine ⟨N, fun n hn ↦ ?_⟩
    simp only [Function.comp_apply, Metric.upperQuasiMetric_apply, max_lt_iff]
    refine ⟨?_, hε⟩
    rw [← map_sub]
    have hpn : p (x n - x₀) < ε / (C + 1) := hN n hn
    calc φ (x n - x₀) ≤ C * p (x n - x₀) := hle (x n - x₀)
      _ ≤ (C + 1) * p (x n - x₀) := by nlinarith [p.nonneg (x n - x₀)]
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hpn hC1
      _ = ε := mul_div_cancel₀ ε hC1.ne'

/-- If $f$-convergence implies $b$-convergence in $(X, p)$ and $\varphi \in X^*$, then
$-\varphi \in X^*$. -/
theorem isAsymmetricDual_neg_of_forwardImpBackward {p : Metric.AsymmetricNorm X}
    (hfb : ForwardImpBackwardConvergence p.quasiMetric) {φ : X →ₗ[ℝ] ℝ}
    (hφ : IsAsymmetricDual p φ) : IsAsymmetricDual p (-φ) := by
  obtain ⟨C₁, hC₁, hneg⟩ := (forwardImpBackwardConvergence_iff_exists_neg_le_mul p).mp hfb
  obtain ⟨C₂, hC₂, hbd⟩ := isAsymmetricDual_iff_exists_bound.mp hφ
  refine isAsymmetricDual_iff_exists_bound.mpr ⟨C₂ * C₁, mul_nonneg hC₂ hC₁.le, fun z ↦ ?_⟩
  calc (-φ) z = φ (-z) := by simp
    _ ≤ C₂ * p (-z) := hbd (-z)
    _ ≤ C₂ * (C₁ * p z) := mul_le_mul_of_nonneg_left (hneg z) hC₂
    _ = C₂ * C₁ * p z := by ring

/-- On $(\mathbb{R}, \|\cdot|_u)$, a linear functional $\varphi : \mathbb{R} \to \mathbb{R}$ lies
in the asymmetric dual if and only if $\varphi(1) \ge 0$. -/
theorem isAsymmetricDual_upperAsymmetricNorm_iff {φ : ℝ →ₗ[ℝ] ℝ} :
    IsAsymmetricDual Metric.upperAsymmetricNorm φ ↔ 0 ≤ φ 1 := by
  rw [isAsymmetricDual_iff_exists_bound]
  constructor
  · rintro ⟨C, _, hle⟩
    have h := hle (-1)
    simp only [map_neg, Metric.upperAsymmetricNorm_apply, show max (-1 : ℝ) 0 = 0 by norm_num,
      mul_zero] at h
    linarith
  · intro h1
    refine ⟨φ 1, h1, fun z ↦ ?_⟩
    have hφz : φ z = z * φ 1 := by simpa [smul_eq_mul] using map_smul φ z (1 : ℝ)
    rw [hφz, Metric.upperAsymmetricNorm_apply, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left z 0) h1

/-! ### Weak forward and backward topologies $\tau_w^f, \tau_w^b$ -/

/-- Basic weak forward neighborhood of $0$:
$V_S(0, \varepsilon) = \{z \in X : \forall \varphi \in S, \varphi(z) < \varepsilon\}$
(`main.tex:376`). -/
def weakForwardNbhdZero (S : Finset (X →ₗ[ℝ] ℝ)) (ε : ℝ) : Set X := {z : X | ∀ φ ∈ S, φ z < ε}
theorem weakForwardNbhdZero_def (S : Finset (X →ₗ[ℝ] ℝ)) (ε : ℝ) :
    weakForwardNbhdZero S ε = {z : X | ∀ φ ∈ S, φ z < ε} := by rfl
@[simp] theorem mem_weakForwardNbhdZero {S : Finset (X →ₗ[ℝ] ℝ)} {ε : ℝ} {z : X} :
    z ∈ weakForwardNbhdZero S ε ↔ ∀ φ ∈ S, φ z < ε := by exact Iff.rfl

/-- Basic weak forward neighborhood of $x$:
$V_S(x, \varepsilon) = x + V_S(0, \varepsilon)$ (`main.tex:374`). -/
def weakForwardNbhd (S : Finset (X →ₗ[ℝ] ℝ)) (x : X) (ε : ℝ) : Set X :=
  {z : X | ∀ φ ∈ S, φ (z - x) < ε}
theorem weakForwardNbhd_def (S : Finset (X →ₗ[ℝ] ℝ)) (x : X) (ε : ℝ) :
    weakForwardNbhd S x ε = {z : X | ∀ φ ∈ S, φ (z - x) < ε} := by rfl
@[simp] theorem mem_weakForwardNbhd {S : Finset (X →ₗ[ℝ] ℝ)} {x z : X} {ε : ℝ} :
    z ∈ weakForwardNbhd S x ε ↔ ∀ φ ∈ S, φ (z - x) < ε := by exact Iff.rfl
theorem mem_weakForwardNbhd_iff_sub_mem_zero {S : Finset (X →ₗ[ℝ] ℝ)} {x z : X} {ε : ℝ} :
    z ∈ weakForwardNbhd S x ε ↔ z - x ∈ weakForwardNbhdZero S ε := by exact Iff.rfl

/-- The generating basis $\mathscr{B}_*$ of $\tau_w^f$ (`main.tex:371–378`). -/
def weakForwardBasis (p : Metric.AsymmetricNorm X) : Set (Set X) :=
  {U | ∃ (S : Finset (X →ₗ[ℝ] ℝ)) (x : X) (ε : ℝ),
    (∀ φ ∈ S, IsAsymmetricDual p φ) ∧ 0 < ε ∧ U = weakForwardNbhd S x ε}
theorem weakForwardBasis_def (p : Metric.AsymmetricNorm X) :
    weakForwardBasis p =
      {U | ∃ (S : Finset (X →ₗ[ℝ] ℝ)) (x : X) (ε : ℝ),
        (∀ φ ∈ S, IsAsymmetricDual p φ) ∧ 0 < ε ∧ U = weakForwardNbhd S x ε} := by rfl
@[simp] theorem mem_weakForwardBasis {p : Metric.AsymmetricNorm X} {U : Set X} :
    U ∈ weakForwardBasis p ↔
      ∃ (S : Finset (X →ₗ[ℝ] ℝ)) (x : X) (ε : ℝ),
        (∀ φ ∈ S, IsAsymmetricDual p φ) ∧ 0 < ε ∧ U = weakForwardNbhd S x ε := by exact Iff.rfl

/-- The weak forward topology $\tau_w^f$ induced by $p$ (`main.tex:369–381`). -/
@[expose, instance_reducible]
def weakForwardTopology (p : Metric.AsymmetricNorm X) : TopologicalSpace X :=
  TopologicalSpace.generateFrom (weakForwardBasis p)
theorem weakForwardTopology_def (p : Metric.AsymmetricNorm X) :
    weakForwardTopology p = TopologicalSpace.generateFrom (weakForwardBasis p) := by rfl

/-- The weak backward topology $\tau_w^b$ induced by $p$ (`main.tex:380`), defined via the
conjugate asymmetric norm $\bar{p}(x) = p(-x)$. -/
@[expose, instance_reducible]
def weakBackwardTopology (p : Metric.AsymmetricNorm X) : TopologicalSpace X :=
  weakForwardTopology (conjAsymmetricNorm p)
theorem weakBackwardTopology_def (p : Metric.AsymmetricNorm X) :
    weakBackwardTopology p = weakForwardTopology (conjAsymmetricNorm p) := by rfl

private theorem exists_pos_le_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ δ > 0, ∀ i ∈ s, δ ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a s ha ih =>
    obtain ⟨δ, hδ, hle⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨min (f a) δ, lt_min (hf a (Finset.mem_insert_self a s)) hδ, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle i his)

/-- `weakForwardBasis p` is a topological basis for `weakForwardTopology p`. -/
theorem isTopologicalBasis_weakForwardBasis (p : Metric.AsymmetricNorm X) :
    @TopologicalSpace.IsTopologicalBasis X (weakForwardTopology p) (weakForwardBasis p) := by
  classical
  let _ : TopologicalSpace X := weakForwardTopology p
  refine ⟨?_, ?_, rfl⟩
  · rintro U₁ ⟨S₁, x₁, ε₁, hS₁, hε₁, rfl⟩ U₂ ⟨S₂, x₂, ε₂, hS₂, hε₂, rfl⟩ z ⟨hz₁, hz₂⟩
    obtain ⟨δ₁, hδ₁, hle₁⟩ := exists_pos_le_finset S₁ (fun φ ↦ ε₁ - φ (z - x₁))
      fun φ hφ ↦ sub_pos.mpr (hz₁ φ hφ)
    obtain ⟨δ₂, hδ₂, hle₂⟩ := exists_pos_le_finset S₂ (fun φ ↦ ε₂ - φ (z - x₂))
      fun φ hφ ↦ sub_pos.mpr (hz₂ φ hφ)
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    refine ⟨weakForwardNbhd (S₁ ∪ S₂) z δ, ?_, ?_, ?_⟩
    · refine ⟨S₁ ∪ S₂, z, δ, fun φ hφ ↦ ?_, hδ, rfl⟩
      rcases Finset.mem_union.mp hφ with h1 | h2
      · exact hS₁ φ h1
      · exact hS₂ φ h2
    · intro φ _; rw [sub_self, map_zero]; exact hδ
    · intro w hw
      refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
      · have hwφ : φ (w - z) < δ := hw φ (Finset.mem_union_left S₂ hφ)
        rw [show w - x₁ = (w - z) + (z - x₁) by abel, map_add]
        linarith [(min_le_left δ₁ δ₂).trans (hle₁ φ hφ)]
      · have hwφ : φ (w - z) < δ := hw φ (Finset.mem_union_right S₁ hφ)
        rw [show w - x₂ = (w - z) + (z - x₂) by abel, map_add]
        linarith [(min_le_right δ₁ δ₂).trans (hle₂ φ hφ)]
  · rw [sUnion_eq_univ_iff]
    intro x
    exact ⟨weakForwardNbhd ∅ x 1,
      ⟨∅, x, 1, fun _ h ↦ (Finset.notMem_empty _ h).elim, zero_lt_one, rfl⟩,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- The forward norm topology $\tau^f$ is finer than $\tau_w^f$. -/
theorem weakForwardTopology_le_forwardTopology (p : Metric.AsymmetricNorm X) :
    forwardTopology p.quasiMetric ≤ weakForwardTopology p := by
  rw [weakForwardTopology_def, le_generateFrom_iff_subset_isOpen]
  rintro U ⟨S, x, ε, hS, hε, rfl⟩
  change @IsOpen X (forwardTopology p.quasiMetric) (weakForwardNbhd S x ε)
  rw [← isForwardOpen_def, isForwardOpen_iff]
  intro z hz
  have hbd : ∀ φ : X →ₗ[ℝ] ℝ, ∃ C : ℝ, 0 ≤ C ∧ (IsAsymmetricDual p φ → ∀ v, φ v ≤ C * p v) := by
    intro φ
    by_cases hφ : IsAsymmetricDual p φ
    · obtain ⟨C, hC, hle⟩ := isAsymmetricDual_iff_exists_bound.mp hφ
      exact ⟨C, hC, fun _ ↦ hle⟩
    · exact ⟨0, le_rfl, fun h ↦ (hφ h).elim⟩
  choose C hC0 hCle using hbd
  obtain ⟨r, hr, hrle⟩ := exists_pos_le_finset S (fun φ ↦ (ε - φ (z - x)) / (C φ + 1)) fun φ hφ ↦
    div_pos (sub_pos.mpr (hz φ hφ)) (by linarith [hC0 φ])
  refine ⟨r, hr, fun w hw φ hφ ↦ ?_⟩
  have hpw : p (w - z) < r := mem_forwardOpenBall.mp hw
  have hC1 : 0 < C φ + 1 := by linarith [hC0 φ]
  rw [show w - x = (w - z) + (z - x) by abel, map_add]
  have h1 : φ (w - z) ≤ C φ * p (w - z) := hCle φ (hS φ hφ) (w - z)
  have h2 : C φ * p (w - z) ≤ (C φ + 1) * p (w - z) := by nlinarith [p.nonneg (w - z)]
  have h3 : (C φ + 1) * p (w - z) < (C φ + 1) * r := mul_lt_mul_of_pos_left hpw hC1
  have h4 : (C φ + 1) * r ≤ ε - φ (z - x) := by
    have := mul_le_mul_of_nonneg_left (hrle φ hφ) hC1.le
    rwa [mul_div_cancel₀ _ hC1.ne'] at this
  linarith

/-- A subset $A \subseteq X$ is *weakly $f$-open* if it is open in $\tau_w^f$. -/
def IsWeaklyForwardOpen (p : Metric.AsymmetricNorm X) (A : Set X) : Prop :=
  @IsOpen X (weakForwardTopology p) A
theorem isWeaklyForwardOpen_def (p : Metric.AsymmetricNorm X) (A : Set X) :
    IsWeaklyForwardOpen p A = @IsOpen X (weakForwardTopology p) A := by rfl
@[simp] theorem isWeaklyForwardOpen_iff {p : Metric.AsymmetricNorm X} {A : Set X} :
    IsWeaklyForwardOpen p A ↔ @IsOpen X (weakForwardTopology p) A := by exact Iff.rfl

/-- A subset $A \subseteq X$ is *weakly $b$-open* if it is open in $\tau_w^b$. -/
def IsWeaklyBackwardOpen (p : Metric.AsymmetricNorm X) (A : Set X) : Prop :=
  @IsOpen X (weakBackwardTopology p) A
theorem isWeaklyBackwardOpen_def (p : Metric.AsymmetricNorm X) (A : Set X) :
    IsWeaklyBackwardOpen p A = @IsOpen X (weakBackwardTopology p) A := by rfl
@[simp] theorem isWeaklyBackwardOpen_iff {p : Metric.AsymmetricNorm X} {A : Set X} :
    IsWeaklyBackwardOpen p A ↔ @IsOpen X (weakBackwardTopology p) A := by exact Iff.rfl

/-- A subset $C \subseteq X$ is *weakly $f$-closed* if closed in $\tau_w^f$ (`main.tex:425`). -/
def IsWeaklyForwardClosed (p : Metric.AsymmetricNorm X) (C : Set X) : Prop :=
  @IsClosed X (weakForwardTopology p) C
theorem isWeaklyForwardClosed_def (p : Metric.AsymmetricNorm X) (C : Set X) :
    IsWeaklyForwardClosed p C = @IsClosed X (weakForwardTopology p) C := by rfl
@[simp] theorem isWeaklyForwardClosed_iff {p : Metric.AsymmetricNorm X} {C : Set X} :
    IsWeaklyForwardClosed p C ↔ @IsClosed X (weakForwardTopology p) C := by exact Iff.rfl

/-- A subset $C \subseteq X$ is *weakly $b$-closed* if closed in $\tau_w^b$ (`main.tex:425`). -/
def IsWeaklyBackwardClosed (p : Metric.AsymmetricNorm X) (C : Set X) : Prop :=
  @IsClosed X (weakBackwardTopology p) C
theorem isWeaklyBackwardClosed_def (p : Metric.AsymmetricNorm X) (C : Set X) :
    IsWeaklyBackwardClosed p C = @IsClosed X (weakBackwardTopology p) C := by rfl
@[simp] theorem isWeaklyBackwardClosed_iff {p : Metric.AsymmetricNorm X} {C : Set X} :
    IsWeaklyBackwardClosed p C ↔ @IsClosed X (weakBackwardTopology p) C := by exact Iff.rfl

/-- A subset $K \subseteq X$ is *weakly $f$-compact* if compact in $\tau_w^f$ (`main.tex:425`). -/
def IsWeaklyForwardCompact (p : Metric.AsymmetricNorm X) (K : Set X) : Prop :=
  @IsCompact X (weakForwardTopology p) K
theorem isWeaklyForwardCompact_def (p : Metric.AsymmetricNorm X) (K : Set X) :
    IsWeaklyForwardCompact p K = @IsCompact X (weakForwardTopology p) K := by rfl
@[simp] theorem isWeaklyForwardCompact_iff {p : Metric.AsymmetricNorm X} {K : Set X} :
    IsWeaklyForwardCompact p K ↔ @IsCompact X (weakForwardTopology p) K := by exact Iff.rfl

/-- A subset $K \subseteq X$ is *weakly $b$-compact* if compact in $\tau_w^b$ (`main.tex:425`). -/
def IsWeaklyBackwardCompact (p : Metric.AsymmetricNorm X) (K : Set X) : Prop :=
  @IsCompact X (weakBackwardTopology p) K
theorem isWeaklyBackwardCompact_def (p : Metric.AsymmetricNorm X) (K : Set X) :
    IsWeaklyBackwardCompact p K = @IsCompact X (weakBackwardTopology p) K := by rfl
@[simp] theorem isWeaklyBackwardCompact_iff {p : Metric.AsymmetricNorm X} {K : Set X} :
    IsWeaklyBackwardCompact p K ↔ @IsCompact X (weakBackwardTopology p) K := by exact Iff.rfl

/-- Every weakly $f$-closed subset of $(X, p)$ is $f$-closed. -/
theorem IsWeaklyForwardClosed.isForwardClosed {p : Metric.AsymmetricNorm X} {C : Set X}
    (hC : IsWeaklyForwardClosed p C) : IsForwardClosed p.quasiMetric C := by
  have hopen : @IsOpen X (weakForwardTopology p) Cᶜ := by
    let _ : TopologicalSpace X := weakForwardTopology p
    exact (isWeaklyForwardClosed_iff.mp hC).isOpen_compl
  have hopen' : @IsOpen X (forwardTopology p.quasiMetric) Cᶜ :=
    weakForwardTopology_le_forwardTopology p Cᶜ hopen
  rw [isForwardClosed_iff]
  let _ : TopologicalSpace X := forwardTopology p.quasiMetric
  exact isOpen_compl_iff.mp hopen'

/-- Every $f$-compact subset of $(X, p)$ is weakly $f$-compact. -/
theorem IsForwardCompact.isWeaklyForwardCompact {p : Metric.AsymmetricNorm X} {K : Set X}
    (hK : IsForwardCompact p.quasiMetric K) : IsWeaklyForwardCompact p K := by
  have hcont : @Continuous X X (forwardTopology p.quasiMetric) (weakForwardTopology p) id :=
    continuous_id_iff_le.mpr (weakForwardTopology_le_forwardTopology p)
  rw [isWeaklyForwardCompact_iff]
  simpa using @IsCompact.image X X (forwardTopology p.quasiMetric) (weakForwardTopology p) K id
    (isForwardCompact_iff.mp hK) hcont

/-! ### Weak $f$-convergence -/

/-- **Definition 3.8** (`main.tex:383–389`): A sequence $\{x_n\}$ is *weakly $f$-convergent* to
$x_0$ ($x_n \stackrel{f}{\rightharpoonup} x_0$) if $\varphi(x_n) \xrightarrow{f} \varphi(x_0)$ in
$(\mathbb{R}, \|\cdot|_u)$ for every $\varphi \in X^*$. -/
def WeaklyForwardConvergesTo (p : Metric.AsymmetricNorm X) (x : ℕ → X) (x₀ : X) : Prop :=
  ∀ φ : X →ₗ[ℝ] ℝ, IsAsymmetricDual p φ →
    ForwardConvergesTo Metric.upperQuasiMetric (fun n ↦ φ (x n)) (φ x₀)
theorem weaklyForwardConvergesTo_def (p : Metric.AsymmetricNorm X) (x : ℕ → X) (x₀ : X) :
    WeaklyForwardConvergesTo p x x₀ =
      (∀ φ : X →ₗ[ℝ] ℝ, IsAsymmetricDual p φ →
        ForwardConvergesTo Metric.upperQuasiMetric (fun n ↦ φ (x n)) (φ x₀)) := by rfl
@[simp] theorem weaklyForwardConvergesTo_iff {p : Metric.AsymmetricNorm X} {x : ℕ → X} {x₀ : X} :
    WeaklyForwardConvergesTo p x x₀ ↔
      ∀ φ : X →ₗ[ℝ] ℝ, IsAsymmetricDual p φ →
        ForwardConvergesTo Metric.upperQuasiMetric (fun n ↦ φ (x n)) (φ x₀) := by exact Iff.rfl

/-- Characterization of weak $f$-convergence (`main.tex:386`):
$x_n \stackrel{f}{\rightharpoonup} x_0$ iff $\|\varphi(x_n) - \varphi(x_0)|_u \to 0$ for all
$\varphi \in X^*$. -/
theorem weaklyForwardConvergesTo_iff_tendsto_upperNorm {p : Metric.AsymmetricNorm X}
    {x : ℕ → X} {x₀ : X} :
    WeaklyForwardConvergesTo p x x₀ ↔
      ∀ φ : X →ₗ[ℝ] ℝ, IsAsymmetricDual p φ →
        Tendsto (fun n ↦ Metric.upperAsymmetricNorm (φ (x n) - φ x₀)) atTop (𝓝 0) := by
  simp only [weaklyForwardConvergesTo_iff, forwardConvergesTo_iff,
    Metric.upperQuasiMetric_eq_upperAsymmetricNorm_quasiMetric,
    Metric.AsymmetricNorm.quasiMetric_apply]

/-- Weak $f$-convergence coincides with sequential convergence in $\tau_w^f$. -/
theorem weaklyForwardConvergesTo_iff_tendsto_weakForwardTopology {p : Metric.AsymmetricNorm X}
    {x : ℕ → X} {x₀ : X} :
    WeaklyForwardConvergesTo p x x₀ ↔
      Tendsto x atTop (@nhds X (weakForwardTopology p) x₀) := by
  let _ : TopologicalSpace X := weakForwardTopology p
  rw [(isTopologicalBasis_weakForwardBasis p).nhds_hasBasis.tendsto_right_iff]
  constructor
  · rintro hx U ⟨⟨S, z, ε, hS, hε, rfl⟩, hx₀⟩
    refine (Finset.eventually_all S).mpr fun φ hφ ↦ ?_
    obtain ⟨N, hN⟩ := forwardConvergesTo_iff_forall_pos.mp (hx φ (hS φ hφ))
      (ε - φ (x₀ - z)) (sub_pos.mpr (hx₀ φ hφ))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    simp only [Metric.upperQuasiMetric_apply, max_lt_iff] at h1
    rw [show x n - z = (x n - x₀) + (x₀ - z) by abel, map_add, map_sub]
    linarith [h1.1]
  · intro hx φ hφ
    rw [forwardConvergesTo_iff_forall_pos]
    intro ε hε
    have hmem : weakForwardNbhd {φ} x₀ ε ∈ weakForwardBasis p :=
      ⟨{φ}, x₀, ε, fun _ hψ ↦ by simpa [Finset.mem_singleton.mp hψ] using hφ, hε, rfl⟩
    have hx₀ : x₀ ∈ weakForwardNbhd {φ} x₀ ε := fun _ _ ↦ by rw [sub_self, map_zero]; exact hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx (weakForwardNbhd {φ} x₀ ε) ⟨hmem, hx₀⟩)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : φ (x n - x₀) < ε := hN n hn φ (Finset.mem_singleton_self φ)
    rw [map_sub] at hlt
    simp [Metric.upperQuasiMetric_apply, hlt, hε]

/-- Strong $f$-convergence implies weak $f$-convergence (`main.tex:392`). -/
theorem ForwardConvergesTo.weaklyForwardConvergesTo {p : Metric.AsymmetricNorm X}
    {x : ℕ → X} {x₀ : X} (hx : ForwardConvergesTo p.quasiMetric x x₀) :
    WeaklyForwardConvergesTo p x x₀ := fun _ hφ ↦ (isForwardForwardContinuous_iff_seq.mp hφ) x x₀ hx

/-- If a sequence in a weakly $f$-closed subset $C$ weakly $f$-converges to $x_0$, then
$x_0 \in C$. -/
theorem IsWeaklyForwardClosed.mem_of_weaklyForwardConvergesTo {p : Metric.AsymmetricNorm X}
    {C : Set X} (hC : IsWeaklyForwardClosed p C) {x : ℕ → X} {x₀ : X} (hxC : ∀ n, x n ∈ C)
    (hx : WeaklyForwardConvergesTo p x x₀) : x₀ ∈ C := by
  let _ : TopologicalSpace X := weakForwardTopology p
  exact (isWeaklyForwardClosed_iff.mp hC).mem_of_tendsto
    (weaklyForwardConvergesTo_iff_tendsto_weakForwardTopology.mp hx) (Eventually.of_forall hxC)

/-! ### Hahn-Banach separation in asymmetric normed spaces -/

/-- Hahn-Banach separation of a nonempty convex set $K$ from a disjoint open $f$-ball
$B^f(x_0, \varepsilon)$: if $p(y - x_0) \ge \varepsilon > 0$ for all $y \in K$, then there exist
$\varphi \in X^*$ and $\delta > 0$ such that $\varphi(y) - \varphi(x_0) \ge \delta$ for all
$y \in K$. -/
theorem exists_asymmetricDual_sep_of_disjoint_forwardOpenBall (p : Metric.AsymmetricNorm X)
    {K : Set X} (hKne : K.Nonempty) (hKconv : Convex ℝ K) (x₀ : X) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ y ∈ K, ε ≤ p (y - x₀)) :
    ∃ φ : X →ₗ[ℝ] ℝ, IsAsymmetricDual p φ ∧ ∃ δ > 0, ∀ y ∈ K, δ ≤ φ y - φ x₀ := by
  let A : Set X := (fun y ↦ y - x₀) '' K
  let B : Set X := {z : X | p z < ε}
  have hAconv : Convex ℝ A := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hKconv hy₁ hy₂ ha hb hab, ?_⟩
    dsimp only; rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  have hBconv : Convex ℝ B := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    have hz₁' : p z₁ < ε := hz₁
    have hz₂' : p z₂ < ε := hz₂
    change p (a • z₁ + b • z₂) < ε
    calc p (a • z₁ + b • z₂) ≤ p (a • z₁) + p (b • z₂) := p.map_add_le _ _
      _ = a * p z₁ + b * p z₂ := by rw [p.map_smul_of_nonneg ha, p.map_smul_of_nonneg hb]
      _ < a * ε + b * ε := by
          by_cases ha0 : a = 0
          · subst ha0; have hb1 : b = 1 := by linarith
            subst hb1; simpa using hz₂'
          · exact add_lt_add_of_lt_of_le
              (mul_lt_mul_of_pos_left hz₁' (lt_of_le_of_ne ha (Ne.symm ha0)))
              (mul_le_mul_of_nonneg_left hz₂'.le hb)
      _ = ε := by rw [← add_mul, hab, one_mul]
  have h0B : (0 : X) ∈ B := by change p 0 < ε; simpa using hε
  have hAB : ∀ z, z ∈ A → z ∈ B → False := by
    rintro _ ⟨y, hy, rfl⟩ hzB; exact not_lt_of_ge (hsep y hy) hzB
  obtain ⟨a₀, ha₀A⟩ := hKne.image (fun y ↦ y - x₀)
  have hpa₀ : ε ≤ p a₀ := by rcases ha₀A with ⟨y₀, hy₀, rfl⟩; exact hsep y₀ hy₀
  have hpa₀_pos : 0 < p a₀ := lt_of_lt_of_le hε hpa₀
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ by rw [h0, p.map_zero] at hpa₀_pos; exact lt_irrefl 0 hpa₀_pos
  let W : Set X := {w : X | ∃ b ∈ B, ∃ a ∈ A, w = b - a + a₀}
  have h0W : (0 : X) ∈ W := ⟨0, h0B, a₀, ha₀A, by abel⟩
  have hBW : B ⊆ W := fun b hb ↦ ⟨b, hb, a₀, ha₀A, by abel⟩
  have hWconv : Convex ℝ W := by
    rintro _ ⟨b₁, hb₁, a₁, ha₁, rfl⟩ _ ⟨b₂, hb₂, a₂, ha₂, rfl⟩ s t hs ht hst
    refine ⟨s • b₁ + t • b₂, hBconv hb₁ hb₂ hs ht hst,
      s • a₁ + t • a₂, hAconv ha₁ ha₂ hs ht hst, ?_⟩
    have hst_a₀ : s • a₀ + t • a₀ = a₀ := by rw [← add_smul, hst, one_smul]
    calc s • (b₁ - a₁ + a₀) + t • (b₂ - a₂ + a₀)
        = (s • b₁ + t • b₂) - (s • a₁ + t • a₂) + (s • a₀ + t • a₀) := by
          simp only [smul_add, smul_sub]; abel
      _ = s • b₁ + t • b₂ - (s • a₁ + t • a₂) + a₀ := by rw [hst_a₀]
  have ha₀W : a₀ ∉ W := by
    rintro ⟨b, hb, a, ha, hba⟩
    have heq : b = a := sub_eq_zero.mp (add_right_cancel (by rw [zero_add]; exact hba.symm))
    subst heq; exact hAB b ha hb
  let Sq : X → Set ℝ := fun z ↦ {t : ℝ | 0 < t ∧ t⁻¹ • z ∈ W}
  have hSq_ne : ∀ z : X, (Sq z).Nonempty := fun z ↦ by
    let t : ℝ := 2 * (p z + ε) / ε
    have ht : 0 < t := div_pos (by linarith [p.nonneg z]) hε
    refine ⟨t, ht, hBW ?_⟩
    change p (t⁻¹ • z) < ε
    rw [p.map_smul_of_nonneg (inv_nonneg.mpr ht.le),
      show t⁻¹ = ε / (2 * (p z + ε)) by simp [t],
      div_mul_eq_mul_div, div_lt_iff₀ (by linarith [p.nonneg z])]
    nlinarith [p.nonneg z]
  have hSq_bdd : ∀ z : X, BddBelow (Sq z) := fun _ ↦ ⟨0, fun _ ht ↦ ht.1.le⟩
  let q : X → ℝ := fun z ↦ sInf (Sq z)
  have hq_nonneg : ∀ z : X, 0 ≤ q z := fun z ↦ Real.sInf_nonneg fun _ ht ↦ ht.1.le
  have hq_le_one : ∀ {w : X}, w ∈ W → q w ≤ 1 := fun {w} hw ↦
    csInf_le (hSq_bdd w) ⟨zero_lt_one, by simpa using hw⟩
  have hq_hom : ∀ c : ℝ, 0 < c → ∀ z : X, q (c • z) = c * q z := fun c hc z ↦ by
    apply le_antisymm
    · rw [← div_le_iff₀' hc]
      refine le_csInf (hSq_ne z) fun t ht ↦ ?_
      rw [div_le_iff₀' hc]
      refine csInf_le (hSq_bdd (c • z)) ⟨mul_pos hc ht.1, ?_⟩
      rw [mul_inv, smul_smul, show c⁻¹ * t⁻¹ * c = t⁻¹ by field_simp [hc.ne']]
      exact ht.2
    · refine le_csInf (hSq_ne (c • z)) fun t ht ↦ ?_
      have hct : c⁻¹ * t ∈ Sq z := ⟨mul_pos (inv_pos.mpr hc) ht.1, by
        rw [mul_inv, inv_inv, ← smul_smul, smul_comm c t⁻¹]; exact ht.2⟩
      calc c * q z ≤ c * (c⁻¹ * t) := mul_le_mul_of_nonneg_left (csInf_le (hSq_bdd z) hct) hc.le
        _ = t := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hq_add : ∀ z₁ z₂ : X, q (z₁ + z₂) ≤ q z₁ + q z₂ := fun z₁ z₂ ↦ by
    have hpair : ∀ t₁ ∈ Sq z₁, ∀ t₂ ∈ Sq z₂, q (z₁ + z₂) ≤ t₁ + t₂ := fun t₁ ht₁ t₂ ht₂ ↦ by
      have ht : 0 < t₁ + t₂ := add_pos ht₁.1 ht₂.1
      refine csInf_le (hSq_bdd (z₁ + z₂)) ⟨ht, ?_⟩
      have hcomb : (t₁ + t₂)⁻¹ • (z₁ + z₂) =
          (t₁ / (t₁ + t₂)) • (t₁⁻¹ • z₁) + (t₂ / (t₁ + t₂)) • (t₂⁻¹ • z₂) := by
        rw [smul_add, smul_smul, smul_smul, div_mul_eq_mul_div, div_mul_eq_mul_div,
          mul_inv_cancel₀ ht₁.1.ne', mul_inv_cancel₀ ht₂.1.ne']
        simp [one_div]
      rw [hcomb]
      exact hWconv ht₁.2 ht₂.2 (div_nonneg ht₁.1.le ht.le) (div_nonneg ht₂.1.le ht.le)
        (by rw [← add_div, div_self ht.ne'])
    have h1 : ∀ t₁ ∈ Sq z₁, q (z₁ + z₂) - t₁ ≤ q z₂ := fun t₁ ht₁ ↦
      le_csInf (hSq_ne z₂) fun t₂ ht₂ ↦ sub_le_iff_le_add'.mpr (hpair t₁ ht₁ t₂ ht₂)
    have h2 : q (z₁ + z₂) - q z₂ ≤ q z₁ :=
      le_csInf (hSq_ne z₁) fun t₁ ht₁ ↦ sub_le_iff_le_add.mpr (by linarith [h1 t₁ ht₁])
    linarith
  have h1_le_qa₀ : 1 ≤ q a₀ := by
    refine le_csInf (hSq_ne a₀) fun t ht ↦ ?_
    by_contra! hlt
    have hmem : (1 - t) • (0 : X) + t • (t⁻¹ • a₀) ∈ W :=
      hWconv h0W ht.2 (sub_nonneg.mpr hlt.le) ht.1.le (by ring)
    rw [smul_zero, zero_add, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul] at hmem
    exact ha₀W hmem
  let toSpan : ℝ →ₗ[ℝ] X := LinearMap.toSpanSingleton ℝ X a₀
  have hinj : Function.Injective toSpan := fun r₁ r₂ h ↦ by
    have hsub : (r₁ - r₂) • a₀ = 0 := by rw [sub_smul, sub_eq_zero]; exact h
    rcases smul_eq_zero.mp hsub with hr | ha
    · exact sub_eq_zero.mp hr
    · exact (ha₀_ne ha).elim
  let e : ℝ ≃ₗ[ℝ] LinearMap.range toSpan := LinearEquiv.ofInjective toSpan hinj
  let f₀ : X →ₗ.[ℝ] ℝ := ⟨LinearMap.range toSpan, e.symm.toLinearMap⟩
  have hf₀_smul : ∀ r : ℝ, f₀ ⟨r • a₀, ⟨r, rfl⟩⟩ = r := fun r ↦ e.symm_apply_apply r
  have hf₀_le : ∀ x : f₀.domain, f₀ x ≤ q x := by
    rintro ⟨v, r, rfl⟩
    rw [show f₀ ⟨toSpan r, ⟨r, rfl⟩⟩ = r from hf₀_smul r]
    change r ≤ q (r • a₀)
    by_cases hr : 0 < r
    · rw [hq_hom r hr a₀]; nlinarith
    · push Not at hr; exact hr.trans (hq_nonneg _)
  obtain ⟨φ, hφ_ext, hφ_le⟩ := exists_extension_of_le_sublinear f₀ q hq_hom hq_add hf₀_le
  have hφa₀ : φ a₀ = 1 := by
    have h := hφ_ext ⟨(1 : ℝ) • a₀, ⟨1, rfl⟩⟩
    rw [hf₀_smul 1] at h; simpa using h
  have hφ_dual : IsAsymmetricDual p φ := by
    refine isAsymmetricDual_iff_exists_bound.mpr ⟨ε⁻¹, inv_nonneg.mpr hε.le, fun z ↦ ?_⟩
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let t : ℝ := ε⁻¹ * p z + η
    have ht : 0 < t := by linarith [mul_nonneg (inv_nonneg.mpr hε.le) (p.nonneg z)]
    have hmemB : t⁻¹ • z ∈ B := by
      change p (t⁻¹ • z) < ε
      rw [p.map_smul_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht]
      have hmul : t * ε = p z + η * ε := by dsimp [t]; field_simp [hε.ne']
      linarith [mul_pos hη hε]
    have h1 : φ (t⁻¹ • z) ≤ 1 := (hφ_le (t⁻¹ • z)).trans (hq_le_one (hBW hmemB))
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ ht, mul_one] at h1
    exact h1
  let δ : ℝ := ε / (2 * p a₀)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδB : δ • a₀ ∈ B := by
    change p (δ • a₀) < ε
    have heq : δ * p a₀ = ε / 2 := by dsimp [δ]; field_simp [hpa₀_pos.ne']
    rw [p.map_smul_of_nonneg hδ.le, heq]; linarith
  refine ⟨φ, hφ_dual, δ, hδ, fun y hy ↦ ?_⟩
  have hle1 : φ (δ • a₀ - (y - x₀) + a₀) ≤ 1 :=
    (hφ_le _).trans (hq_le_one ⟨δ • a₀, hδB, y - x₀, ⟨y, hy, rfl⟩, rfl⟩)
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hφa₀, mul_one] at hle1
  linarith

/-! ### Theorem 3.9: Disproof of literal backward statement & sharp repairs -/

/-- Counterexample refuting the literal backward-distance conclusion of **Theorem 3.9**
(`\label{Mazur}`, `main.tex:395–423`): on $(\mathbb{R}, \|\cdot|_u)$, the constant sequence
$x_n = 0$ weakly $f$-converges to $x_0 = 1$, yet every $y \in \mathrm{conv}\{x_n\} = \{0\}$
satisfies $\|x_0 - y|_u = 1 > 1/2$. -/
theorem not_mazur_backward_in_general :
    ∃ (x : ℕ → ℝ) (x₀ : ℝ) (ε : ℝ), 0 < ε ∧
      WeaklyForwardConvergesTo Metric.upperAsymmetricNorm x x₀ ∧
      ∀ y ∈ convexHull ℝ (Set.range x), ε < Metric.upperAsymmetricNorm (x₀ - y) := by
  refine ⟨fun _ ↦ 0, 1, 1 / 2, by norm_num, ?_, ?_⟩
  · intro φ hφ
    have hφ1 : 0 ≤ φ 1 := isAsymmetricDual_upperAsymmetricNorm_iff.mp hφ
    rw [forwardConvergesTo_iff]
    have heq : (fun _ : ℕ ↦ Metric.upperQuasiMetric (φ 1) (φ 0)) = fun _ ↦ 0 := by
      ext _
      simp only [map_zero, Metric.upperQuasiMetric_apply, zero_sub]
      exact max_eq_right (neg_nonpos.mpr hφ1)
    rw [heq]
    exact tendsto_const_nhds
  · intro y hy
    have hrange : Set.range (fun _ : ℕ ↦ (0 : ℝ)) = {0} := by ext r; simp
    rw [hrange, convexHull_singleton, Set.mem_singleton_iff] at hy
    subst hy
    norm_num [Metric.upperAsymmetricNorm_apply]

/-- Universal negation of the literal backward-distance statement of **Theorem 3.9**
(`\label{Mazur}`, `main.tex:395–423`). -/
theorem not_forall_mazur_backward :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] (p : Metric.AsymmetricNorm X)
      (x : ℕ → X) (x₀ : X), WeaklyForwardConvergesTo p x x₀ →
        ∀ ε > 0, ∃ y ∈ convexHull ℝ (Set.range x), p (x₀ - y) ≤ ε) := by
  intro h
  obtain ⟨x, x₀, ε, hε, hconv, hgt⟩ := not_mazur_backward_in_general
  obtain ⟨y, hy, hle⟩ := h ℝ Metric.upperAsymmetricNorm x x₀ hconv ε hε
  exact not_lt_of_ge hle (hgt y hy)

private theorem mem_convexHull_range_exists_finset_sum {x : ℕ → X} {y : X}
    (hy : y ∈ convexHull ℝ (Set.range x)) :
    ∃ (s : Finset ℕ) (α : ℕ → ℝ),
      (∀ i ∈ s, 0 ≤ α i) ∧ ∑ i ∈ s, α i = 1 ∧ ∑ i ∈ s, α i • x i = y := by
  classical
  rw [convexHull_eq_union_convexHull_finite_subsets] at hy
  simp only [Set.mem_iUnion] at hy
  obtain ⟨t, ht, hyt⟩ := hy
  rw [Finset.convexHull_eq] at hyt
  obtain ⟨w, hw0, hw1, hcm⟩ := hyt
  have hpick : ∀ v : X, ∃ n : ℕ, v ∈ t → x n = v := fun v ↦ by
    by_cases hv : v ∈ t
    · obtain ⟨n, hn⟩ := ht hv; exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h ↦ (hv h).elim⟩
  choose idx hidx using hpick
  have hinj : Set.InjOn idx (t : Set X) := fun v₁ hv₁ v₂ hv₂ h ↦ by
    rw [← hidx v₁ hv₁, ← hidx v₂ hv₂, h]
  let s : Finset ℕ := t.image idx
  let α : ℕ → ℝ := fun i ↦ if ∃ v ∈ t, idx v = i then w (x i) else 0
  have hα_idx : ∀ v ∈ t, α (idx v) = w v := fun v hv ↦ by
    have hex : ∃ u ∈ t, idx u = idx v := ⟨v, hv, rfl⟩
    dsimp [α]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim, hidx v hv]
  refine ⟨s, α, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
    rw [hα_idx v hv]; exact hw0 v hv
  · rw [Finset.sum_image hinj]
    calc ∑ v ∈ t, α (idx v) = ∑ v ∈ t, w v := Finset.sum_congr rfl fun v hv ↦ hα_idx v hv
      _ = 1 := hw1
  · rw [Finset.sum_image hinj]
    calc ∑ v ∈ t, α (idx v) • x (idx v)
        = ∑ v ∈ t, w v • v := Finset.sum_congr rfl fun v hv ↦ by rw [hα_idx v hv, hidx v hv]
      _ = t.centerMass w id := by rw [Finset.centerMass, hw1, inv_one, one_smul]; rfl
      _ = y := hcm

/-- **Repaired Forward Mazur Theorem** (`\label{Mazur}`, `main.tex:395–423`, convex hull form):
if $x_n \stackrel{f}{\rightharpoonup} x_0$, then for every $\varepsilon > 0$ there exists
$y \in \mathrm{conv}\{x_n\}$ such that $p(y - x_0) \le \varepsilon$. -/
theorem exists_mem_convexHull_forward_le_of_weaklyForwardConvergesTo
    (p : Metric.AsymmetricNorm X) {x : ℕ → X} {x₀ : X}
    (hx : WeaklyForwardConvergesTo p x x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ convexHull ℝ (Set.range x), p (y - x₀) ≤ ε := by
  by_contra! h
  have hne : (convexHull ℝ (Set.range x)).Nonempty :=
    ⟨x 0, subset_convexHull ℝ (Set.range x) ⟨0, rfl⟩⟩
  obtain ⟨φ, hφ, δ, hδ, hsep⟩ := exists_asymmetricDual_sep_of_disjoint_forwardOpenBall p hne
    (convex_convexHull ℝ (Set.range x)) x₀ hε (fun y hy ↦ (h y hy).le)
  obtain ⟨N, hN⟩ := forwardConvergesTo_iff_forall_pos.mp (hx φ hφ) δ hδ
  have hlt := hN N le_rfl
  simp only [Metric.upperQuasiMetric_apply, max_lt_iff] at hlt
  have hge := hsep (x N) (subset_convexHull ℝ (Set.range x) ⟨N, rfl⟩)
  linarith [hlt.1]

/-- **Repaired Forward Mazur Theorem** (`\label{Mazur}`, `main.tex:395–423`, explicit finite convex
combination form): if $x_n \stackrel{f}{\rightharpoonup} x_0$, then for every $\varepsilon > 0$
there exist $s \subset \mathbb{N}$ finite and $\alpha_i \ge 0$ with $\sum_{i \in s} \alpha_i = 1$
such that $p((\sum_{i \in s} \alpha_i x_i) - x_0) \le \varepsilon$. -/
theorem exists_convex_comb_forward_le_of_weaklyForwardConvergesTo
    (p : Metric.AsymmetricNorm X) {x : ℕ → X} {x₀ : X}
    (hx : WeaklyForwardConvergesTo p x x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (α : ℕ → ℝ),
      (∀ i ∈ s, 0 ≤ α i) ∧ ∑ i ∈ s, α i = 1 ∧ p ((∑ i ∈ s, α i • x i) - x₀) ≤ ε := by
  obtain ⟨y, hy, hle⟩ := exists_mem_convexHull_forward_le_of_weaklyForwardConvergesTo p hx hε
  obtain ⟨s, α, hα0, hα1, hsum⟩ := mem_convexHull_range_exists_finset_sum hy
  exact ⟨s, α, hα0, hα1, by rwa [hsum]⟩

/-- **Repaired Backward Mazur Theorem under $f \Rightarrow b$** (`\label{Mazur}`,
`main.tex:395–423`, convex hull form): if $f$-convergence implies $b$-convergence and
$x_n \stackrel{f}{\rightharpoonup} x_0$, then for every $\varepsilon > 0$ there exists
$y \in \mathrm{conv}\{x_n\}$ such that $p(x_0 - y) \le \varepsilon$. -/
theorem exists_mem_convexHull_backward_le_of_weaklyForwardConvergesTo
    (p : Metric.AsymmetricNorm X) (hfb : ForwardImpBackwardConvergence p.quasiMetric)
    {x : ℕ → X} {x₀ : X} (hx : WeaklyForwardConvergesTo p x x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ convexHull ℝ (Set.range x), p (x₀ - y) ≤ ε := by
  obtain ⟨C, hC, hneg⟩ := (forwardImpBackwardConvergence_iff_exists_neg_le_mul p).mp hfb
  obtain ⟨y, hy, hle⟩ := exists_mem_convexHull_forward_le_of_weaklyForwardConvergesTo p hx
    (div_pos hε hC)
  refine ⟨y, hy, ?_⟩
  rw [show x₀ - y = -(y - x₀) by abel]
  calc p (-(y - x₀)) ≤ C * p (y - x₀) := hneg (y - x₀)
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hle hC.le
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- **Repaired Backward Mazur Theorem under $f \Rightarrow b$** (`\label{Mazur}`,
`main.tex:395–423`, explicit finite convex combination form): if $f$-convergence implies
$b$-convergence and $x_n \stackrel{f}{\rightharpoonup} x_0$, then for every $\varepsilon > 0$
there exists a finite convex combination $y = \sum_{i \in s} \alpha_i x_i$ with
$p(x_0 - y) \le \varepsilon$. -/
theorem exists_convex_comb_backward_le_of_weaklyForwardConvergesTo
    (p : Metric.AsymmetricNorm X) (hfb : ForwardImpBackwardConvergence p.quasiMetric)
    {x : ℕ → X} {x₀ : X} (hx : WeaklyForwardConvergesTo p x x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (α : ℕ → ℝ),
      (∀ i ∈ s, 0 ≤ α i) ∧ ∑ i ∈ s, α i = 1 ∧ p (x₀ - ∑ i ∈ s, α i • x i) ≤ ε := by
  obtain ⟨y, hy, hle⟩ :=
    exists_mem_convexHull_backward_le_of_weaklyForwardConvergesTo p hfb hx hε
  obtain ⟨s, α, hα0, hα1, hsum⟩ := mem_convexHull_range_exists_finset_sum hy
  exact ⟨s, α, hα0, hα1, by rwa [hsum]⟩

/-! ### Topological consequences for Sections 4 & 5 -/

private theorem isOpen_weakForwardNbhd_singleton {p : Metric.AsymmetricNorm X} {φ : X →ₗ[ℝ] ℝ}
    (hφ : IsAsymmetricDual p φ) (x : X) {ε : ℝ} (hε : 0 < ε) :
    @IsOpen X (weakForwardTopology p) (weakForwardNbhd {φ} x ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨{φ}, x, ε, fun _ hψ ↦ by simpa [Finset.mem_singleton.mp hψ] using hφ, hε, rfl⟩

/-- Every $f$-closed convex subset $C \subseteq X$ is weakly $f$-closed. -/
theorem IsForwardClosed.isWeaklyForwardClosed_of_convex {p : Metric.AsymmetricNorm X}
    {C : Set X} (hC : IsForwardClosed p.quasiMetric C) (hCconv : Convex ℝ C) :
    IsWeaklyForwardClosed p C := by
  let _ : TopologicalSpace X := weakForwardTopology p
  rw [isWeaklyForwardClosed_iff, ← isOpen_compl_iff]
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  · rw [isOpen_iff_forall_mem_open]
    intro x₀ hx₀
    have hopen : IsForwardOpen p.quasiMetric Cᶜ := by
      rw [isForwardOpen_def]; let _ : TopologicalSpace X := forwardTopology p.quasiMetric
      exact (isForwardClosed_iff.mp hC).isOpen_compl
    obtain ⟨ε, hε, hball⟩ := isForwardOpen_iff.mp hopen x₀ hx₀
    have hsep : ∀ y ∈ C, ε ≤ p (y - x₀) := fun y hy ↦ by
      by_contra! hlt; exact hball (mem_forwardOpenBall.mpr hlt) hy
    obtain ⟨φ, hφ, δ, hδ, hφsep⟩ :=
      exists_asymmetricDual_sep_of_disjoint_forwardOpenBall p hCne hCconv x₀ hε hsep
    refine ⟨weakForwardNbhd {φ} x₀ δ, fun y hy hyC ↦ ?_,
      isOpen_weakForwardNbhd_singleton hφ x₀ hδ, fun _ _ ↦ by rw [sub_self, map_zero]; exact hδ⟩
    have hlt : φ (y - x₀) < δ := hy φ (Finset.mem_singleton_self φ)
    rw [map_sub] at hlt; linarith [hφsep y hyC]

/-- Under $f$-convergence $\Rightarrow$ $b$-convergence, $\tau_w^f$ is Hausdorff ($T_2$). -/
theorem t2Space_weakForwardTopology_of_forwardImpBackward (p : Metric.AsymmetricNorm X)
    (hfb : ForwardImpBackwardConvergence p.quasiMetric) :
    @T2Space X (weakForwardTopology p) := by
  let _ : TopologicalSpace X := weakForwardTopology p
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨C, _, hneg⟩ := (forwardImpBackwardConvergence_iff_exists_neg_le_mul p).mp hfb
  have hpos : 0 < p (y - x) := by
    rcases eq_or_lt_of_le (p.nonneg (y - x)) with h0 | hlt
    · exfalso
      have h1 : p (y - x) = 0 := h0.symm
      have h2 : p (-(y - x)) = 0 :=
        le_antisymm ((hneg (y - x)).trans (by rw [h1, mul_zero])) (p.nonneg _)
      exact hxy (sub_eq_zero.mp (p.eq_zero_of_eq_zero h1 h2)).symm
    · exact hlt
  obtain ⟨φ, hφ, δ, hδ, hsep⟩ := exists_asymmetricDual_sep_of_disjoint_forwardOpenBall p
    (Set.singleton_nonempty y) (convex_singleton y) x hpos
    (fun _ hz ↦ by rw [Set.mem_singleton_iff.mp hz])
  have hnegφ : IsAsymmetricDual p (-φ) := isAsymmetricDual_neg_of_forwardImpBackward hfb hφ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  refine ⟨weakForwardNbhd {φ} x (δ / 2), weakForwardNbhd {-φ} y (δ / 2),
    isOpen_weakForwardNbhd_singleton hφ x hδ2, isOpen_weakForwardNbhd_singleton hnegφ y hδ2,
    fun _ _ ↦ by rw [sub_self, map_zero]; exact hδ2,
    fun _ _ ↦ by rw [sub_self, map_zero]; exact hδ2, Set.disjoint_left.mpr fun z hzu hzv ↦ ?_⟩
  have h1 : φ (z - x) < δ / 2 := hzu φ (Finset.mem_singleton_self φ)
  have h2 : (-φ) (z - y) < δ / 2 := hzv (-φ) (Finset.mem_singleton_self (-φ))
  simp only [map_sub, LinearMap.neg_apply] at h1 h2
  linarith [hsep y (Set.mem_singleton y)]

/-- Under $f$-convergence $\Rightarrow$ $b$-convergence, every weakly $f$-compact set is
weakly $f$-closed. -/
theorem IsWeaklyForwardCompact.isWeaklyForwardClosed_of_forwardImpBackward
    {p : Metric.AsymmetricNorm X} (hfb : ForwardImpBackwardConvergence p.quasiMetric)
    {K : Set X} (hK : IsWeaklyForwardCompact p K) : IsWeaklyForwardClosed p K := by
  let _ : TopologicalSpace X := weakForwardTopology p
  have _ : T2Space X := t2Space_weakForwardTopology_of_forwardImpBackward p hfb
  exact (isWeaklyForwardCompact_iff.mp hK).isClosed

/-- Under $f$-convergence $\Rightarrow$ $b$-convergence, every weakly $f$-compact set is
$f$-closed. -/
theorem IsWeaklyForwardCompact.isForwardClosed_of_forwardImpBackward
    {p : Metric.AsymmetricNorm X} (hfb : ForwardImpBackwardConvergence p.quasiMetric)
    {K : Set X} (hK : IsWeaklyForwardCompact p K) : IsForwardClosed p.quasiMetric K :=
  (hK.isWeaklyForwardClosed_of_forwardImpBackward hfb).isForwardClosed

/-- Every $f$-closed convex subset of a weakly $f$-compact set is weakly $f$-compact. -/
theorem IsWeaklyForwardCompact.subset_isWeaklyForwardCompact_of_isForwardClosed_of_convex
    {p : Metric.AsymmetricNorm X} {K D : Set X} (hK : IsWeaklyForwardCompact p K)
    (hDK : D ⊆ K) (hDcl : IsForwardClosed p.quasiMetric D) (hDconv : Convex ℝ D) :
    IsWeaklyForwardCompact p D := by
  let _ : TopologicalSpace X := weakForwardTopology p
  exact (isWeaklyForwardCompact_iff.mp hK).of_isClosed_subset
    (isWeaklyForwardClosed_iff.mp (hDcl.isWeaklyForwardClosed_of_convex hDconv)) hDK

end Papers.arxiv_2305_08856

end
