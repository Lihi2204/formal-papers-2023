module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, "Best
   proximity point of generalized $\theta-\phi-$proximal non-self contractions",
   arXiv:2309.08606, https://arxiv.org/abs/2309.08606. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.BestProximity
public import PaperLib.Topology.FixedPoint.WeakPProperty
public import PaperLib.Topology.FixedPoint.ThetaPhiContraction

/-!
# Generalized $\theta$-$\phi$-Proximal Contractions and Shared Engines

Foundational definitions, boundary-extension characterizations, proximal iteration sequences,
Cauchy sequence engines, and best-proximity identification and uniqueness results for
generalized $\theta$-$\phi$-proximal non-self contractions $T : A \to B$ of the first and second
kinds.

## Main declarations

- `phi_one_and_lt_self`: $\varphi(1) = 1$ and $\varphi(t) < t$ for all $t > 1$ when
  $\varphi \in \Phi$.
- `proximalLinearComb`, `proximalLinearComb_def`, `proximalLinearComb_apply`,
  `proximalLinearComb_nonneg`: five-term proximal distance linear combination.
- `IsGenThetaPhiProximalContraction1`, `isGenThetaPhiProximalContraction1_def`,
  `isGenThetaPhiProximalContraction1_iff`,
  `isGenThetaPhiProximalContraction1_iff_thetaZeroExt`: generalized $\theta$-$\phi$-proximal
  contractions of the first kind on $A \to B$ and their `thetaZeroExt` characterization.
- `IsGenThetaPhiProximalContraction2`, `isGenThetaPhiProximalContraction2_def`,
  `isGenThetaPhiProximalContraction2_iff`,
  `isGenThetaPhiProximalContraction2_iff_thetaZeroExt`: generalized $\theta$-$\phi$-proximal
  contractions of the second kind on $A \to B$ and their `thetaZeroExt` characterization.
- `IsProximalSeq`, `isProximalSeq_def`, `isProximalSeq_iff`, `IsProximalSeq.dist_succ_eq`,
  `IsProximalSeq.mem_proximalSubset`, `exists_isProximalSeq`: proximal iteration sequences
  $d(u_{n+1}, T u_n) = \mathrm{setInfDist}(A, B)$ in $A$ and their existence from
  $T(A_0) \subseteq B_0$.
- `cauchySeq_of_four_point_thetaPhi`, `isProximalSeq_cauchySeq_of_contraction1`,
  `isProximalSeq_image_cauchySeq_of_contraction2`,
  `isProximalSeq_cauchySeq_of_contraction2_of_weakPProperty`: four-point $\theta$-$\phi$
  contraction sequence engine and its applications to first-kind and second-kind proximal
  sequences.
- `isBestProximityPoint_of_tendsto_of_contraction1`,
  `eq_of_isBestProximityPoint_of_contraction1`,
  `apply_eq_of_isBestProximityPoint_of_contraction2`,
  `eq_of_isBestProximityPoint_of_contraction2`: best proximity point limit identification and
  uniqueness lemmas.

## Source correspondence

- Source: `main.tex` (`arXiv:2309.08606v1`).
- Section 2, Lemma 2.6: `phi_one_and_lt_self`.
- Section 3, Definition 3.1: `proximalLinearComb`, `IsGenThetaPhiProximalContraction1`, and
  their API lemmas.
- Section 3, Definition 3.2: `IsGenThetaPhiProximalContraction2` and its API lemmas.
- Section 3, Theorems 3.3, 3.4, and 3.5 shared machinery:
  `IsProximalSeq`, `exists_isProximalSeq`, `cauchySeq_of_four_point_thetaPhi`,
  `isProximalSeq_cauchySeq_of_contraction1`, `isProximalSeq_image_cauchySeq_of_contraction2`,
  `isProximalSeq_cauchySeq_of_contraction2_of_weakPProperty`,
  `isBestProximityPoint_of_tendsto_of_contraction1`,
  `eq_of_isBestProximityPoint_of_contraction1`,
  `apply_eq_of_isBestProximityPoint_of_contraction2`,
  `eq_of_isBestProximityPoint_of_contraction2`.
-/

public section

open Set Filter PaperLib.FixedPoint
open scoped Topology

namespace Papers.arxiv_2309_08606

section Preliminary

/-- Every function $\varphi \in \Phi$ satisfies $\varphi(1) = 1$ and $\varphi(t) < t$ for all
$t > 1$. -/
theorem phi_one_and_lt_self {φ : ℝ → ℝ} (hφ : IsPhiFunction φ) :
    φ 1 = 1 ∧ ∀ t > 1, φ t < t :=
  ⟨hφ.map_one, fun _ ht ↦ hφ.apply_lt_self ht⟩

end Preliminary

section ProximalContractions

/-- Five-term linear combination of distances appearing in generalized $\theta$-$\phi$-proximal
contractions. -/
@[nolint defsWithUnderscore]
def proximalLinearComb (a b c h dvv duv duv' dvu duv2 : ℝ) : ℝ :=
  a * dvv + b * duv + c * duv' + h * (dvu + duv2)

/-- Unfolding identity for `proximalLinearComb`. -/
theorem proximalLinearComb_def (a b c h dvv duv duv' dvu duv2 : ℝ) :
    proximalLinearComb a b c h dvv duv duv' dvu duv2 =
      a * dvv + b * duv + c * duv' + h * (dvu + duv2) := by
  rfl

/-- Evaluation formula for `proximalLinearComb`. -/
@[simp, grind =]
theorem proximalLinearComb_apply (a b c h dvv duv duv' dvu duv2 : ℝ) :
    proximalLinearComb a b c h dvv duv duv' dvu duv2 =
      a * dvv + b * duv + c * duv' + h * (dvu + duv2) := by
  rfl

/-- Nonnegativity of `proximalLinearComb` under nonnegative coefficients and distances. -/
theorem proximalLinearComb_nonneg {a b c h dvv duv duv' dvu duv2 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hdvv : 0 ≤ dvv) (hduv : 0 ≤ duv) (hduv' : 0 ≤ duv')
    (hdvu : 0 ≤ dvu) (hduv2 : 0 ≤ duv2) :
    0 ≤ proximalLinearComb a b c h dvv duv duv' dvu duv2 := by
  rw [proximalLinearComb_apply]
  positivity

/-- A mapping $T : A \to B$ is a *generalized $\theta$-$\phi$-proximal contraction of the first
kind* if there exist $\theta \in \Theta$, $\varphi \in \Phi$, and $a, b, c, h \ge 0$ with
$a + b + c + 2h \le 1$ and $c \neq 1$ such that whenever $u_1, u_2, v_1, v_2 \in A$ satisfy
$u_1 \neq u_2$ and $d(u_1, T v_1) = d(u_2, T v_2) = \mathrm{setInfDist}(A, B)$, the linear
combination $R$ is positive and $\theta(d(u_1, u_2)) \le \varphi(\theta(R))$. -/
@[nolint defsWithUnderscore]
def IsGenThetaPhiProximalContraction1 {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (T : A → B) : Prop :=
  ∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ,
    IsThetaFunction θ ∧ IsPhiFunction φ ∧
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ a + b + c + 2 * h ≤ 1 ∧ c ≠ 1 ∧
      ∀ u₁ u₂ v₁ v₂ : A,
        u₁ ≠ u₂ →
        dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
        dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
        let R := proximalLinearComb a b c h (dist (v₁ : X) (v₂ : X))
          (dist (u₁ : X) (v₁ : X)) (dist (u₂ : X) (v₂ : X))
          (dist (v₁ : X) (u₂ : X)) (dist (v₂ : X) (u₁ : X))
        0 < R ∧ θ (dist (u₁ : X) (u₂ : X)) ≤ φ (θ R)

/-- Unfolding identity for `IsGenThetaPhiProximalContraction1`. -/
theorem isGenThetaPhiProximalContraction1_def {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (T : A → B) :
    IsGenThetaPhiProximalContraction1 T =
      (∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ,
        IsThetaFunction θ ∧ IsPhiFunction φ ∧
          0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ a + b + c + 2 * h ≤ 1 ∧ c ≠ 1 ∧
          ∀ u₁ u₂ v₁ v₂ : A,
            u₁ ≠ u₂ →
            dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
            dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
            let R := proximalLinearComb a b c h (dist (v₁ : X) (v₂ : X))
              (dist (u₁ : X) (v₁ : X)) (dist (u₂ : X) (v₂ : X))
              (dist (v₁ : X) (u₂ : X)) (dist (v₂ : X) (u₁ : X))
            0 < R ∧ θ (dist (u₁ : X) (u₂ : X)) ≤ φ (θ R)) := by
  rfl

/-- Unfolding characterization for `IsGenThetaPhiProximalContraction1`. -/
@[grind =]
theorem isGenThetaPhiProximalContraction1_iff {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    {T : A → B} :
    IsGenThetaPhiProximalContraction1 T ↔
      ∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ,
        IsThetaFunction θ ∧ IsPhiFunction φ ∧
          0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ a + b + c + 2 * h ≤ 1 ∧ c ≠ 1 ∧
          ∀ u₁ u₂ v₁ v₂ : A,
            u₁ ≠ u₂ →
            dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
            dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
            let R := proximalLinearComb a b c h (dist (v₁ : X) (v₂ : X))
              (dist (u₁ : X) (v₁ : X)) (dist (u₂ : X) (v₂ : X))
              (dist (v₁ : X) (u₂ : X)) (dist (v₂ : X) (u₁ : X))
            0 < R ∧ θ (dist (u₁ : X) (u₂ : X)) ≤ φ (θ R) :=
  Iff.rfl

/-- A mapping $T : A \to B$ is a *generalized $\theta$-$\phi$-proximal contraction of the second
kind* if there exist $\theta \in \Theta$, $\varphi \in \Phi$, and $a, b, c, h \ge 0$ with
$a + b + c + 2h \le 1$ and $c \neq 1$ such that whenever $u_1, u_2, v_1, v_2 \in A$ satisfy
$T u_1 \neq T u_2$ and $d(u_1, T v_1) = d(u_2, T v_2) = \mathrm{setInfDist}(A, B)$, the image
linear combination $R$ is positive and $\theta(d(T u_1, T u_2)) \le \varphi(\theta(R))$. -/
@[nolint defsWithUnderscore]
def IsGenThetaPhiProximalContraction2 {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (T : A → B) : Prop :=
  ∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ,
    IsThetaFunction θ ∧ IsPhiFunction φ ∧
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ a + b + c + 2 * h ≤ 1 ∧ c ≠ 1 ∧
      ∀ u₁ u₂ v₁ v₂ : A,
        T u₁ ≠ T u₂ →
        dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
        dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
        let R := proximalLinearComb a b c h (dist (T v₁ : X) (T v₂ : X))
          (dist (T u₁ : X) (T v₁ : X)) (dist (T u₂ : X) (T v₂ : X))
          (dist (T v₁ : X) (T u₂ : X)) (dist (T v₂ : X) (T u₁ : X))
        0 < R ∧ θ (dist (T u₁ : X) (T u₂ : X)) ≤ φ (θ R)

/-- Unfolding identity for `IsGenThetaPhiProximalContraction2`. -/
theorem isGenThetaPhiProximalContraction2_def {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (T : A → B) :
    IsGenThetaPhiProximalContraction2 T =
      (∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ,
        IsThetaFunction θ ∧ IsPhiFunction φ ∧
          0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ a + b + c + 2 * h ≤ 1 ∧ c ≠ 1 ∧
          ∀ u₁ u₂ v₁ v₂ : A,
            T u₁ ≠ T u₂ →
            dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
            dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
            let R := proximalLinearComb a b c h (dist (T v₁ : X) (T v₂ : X))
              (dist (T u₁ : X) (T v₁ : X)) (dist (T u₂ : X) (T v₂ : X))
              (dist (T v₁ : X) (T u₂ : X)) (dist (T v₂ : X) (T u₁ : X))
            0 < R ∧ θ (dist (T u₁ : X) (T u₂ : X)) ≤ φ (θ R)) := by
  rfl

/-- Unfolding characterization for `IsGenThetaPhiProximalContraction2`. -/
@[grind =]
theorem isGenThetaPhiProximalContraction2_iff {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    {T : A → B} :
    IsGenThetaPhiProximalContraction2 T ↔
      ∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ,
        IsThetaFunction θ ∧ IsPhiFunction φ ∧
          0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ a + b + c + 2 * h ≤ 1 ∧ c ≠ 1 ∧
          ∀ u₁ u₂ v₁ v₂ : A,
            T u₁ ≠ T u₂ →
            dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
            dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
            let R := proximalLinearComb a b c h (dist (T v₁ : X) (T v₂ : X))
              (dist (T u₁ : X) (T v₁ : X)) (dist (T u₂ : X) (T v₂ : X))
              (dist (T v₁ : X) (T u₂ : X)) (dist (T v₂ : X) (T u₁ : X))
            0 < R ∧ θ (dist (T u₁ : X) (T u₂ : X)) ≤ φ (θ R) :=
  Iff.rfl

private lemma theta_le_phi_iff_thetaZeroExt {θ φ : ℝ → ℝ}
    (hθ : IsThetaFunction θ) (hφ : IsPhiFunction φ)
    {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R) :
    (0 < R ∧ θ d ≤ φ (θ R)) ↔ thetaZeroExt θ d ≤ φ (thetaZeroExt θ R) := by
  rw [thetaZeroExt_of_pos hd]
  constructor
  · rintro ⟨hR_pos, hle⟩
    rwa [thetaZeroExt_of_pos hR_pos]
  · intro hle
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · rw [thetaZeroExt_zero, hφ.map_one] at hle
      linarith [hθ.one_lt hd]
    · rw [thetaZeroExt_of_pos hR_pos] at hle
      exact ⟨hR_pos, hle⟩

/-- Boundary-extension characterization of generalized $\theta$-$\phi$-proximal contractions of
the first kind on metric spaces. -/
theorem isGenThetaPhiProximalContraction1_iff_thetaZeroExt {X : Type*} [MetricSpace X]
    {A B : Set X} {T : A → B} :
    IsGenThetaPhiProximalContraction1 T ↔
      ∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ,
        IsThetaFunction θ ∧ IsPhiFunction φ ∧
          0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ a + b + c + 2 * h ≤ 1 ∧ c ≠ 1 ∧
          ∀ u₁ u₂ v₁ v₂ : A,
            u₁ ≠ u₂ →
            dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
            dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
            thetaZeroExt θ (dist (u₁ : X) (u₂ : X)) ≤
              φ (thetaZeroExt θ (proximalLinearComb a b c h (dist (v₁ : X) (v₂ : X))
                (dist (u₁ : X) (v₁ : X)) (dist (u₂ : X) (v₂ : X))
                (dist (v₁ : X) (u₂ : X)) (dist (v₂ : X) (u₁ : X)))) := by
  rw [isGenThetaPhiProximalContraction1_iff]
  refine exists_congr fun θ ↦ exists_congr fun φ ↦
    exists_congr fun a ↦ exists_congr fun b ↦
      exists_congr fun c ↦ exists_congr fun h ↦
        and_congr_right fun hθ ↦ and_congr_right fun hφ ↦
          and_congr_right fun ha ↦ and_congr_right fun hb ↦
            and_congr_right fun hc ↦ and_congr_right fun hh ↦
              and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun u₁ ↦ forall_congr' fun u₂ ↦
    forall_congr' fun v₁ ↦ forall_congr' fun v₂ ↦
      imp_congr_right fun hne ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact theta_le_phi_iff_thetaZeroExt hθ hφ (dist_pos.mpr (Subtype.coe_ne_coe.mpr hne))
    (proximalLinearComb_nonneg ha hb hc hh
      dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg)

/-- Boundary-extension characterization of generalized $\theta$-$\phi$-proximal contractions of
the second kind on metric spaces. -/
theorem isGenThetaPhiProximalContraction2_iff_thetaZeroExt {X : Type*} [MetricSpace X]
    {A B : Set X} {T : A → B} :
    IsGenThetaPhiProximalContraction2 T ↔
      ∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ,
        IsThetaFunction θ ∧ IsPhiFunction φ ∧
          0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ a + b + c + 2 * h ≤ 1 ∧ c ≠ 1 ∧
          ∀ u₁ u₂ v₁ v₂ : A,
            T u₁ ≠ T u₂ →
            dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
            dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
            thetaZeroExt θ (dist (T u₁ : X) (T u₂ : X)) ≤
              φ (thetaZeroExt θ (proximalLinearComb a b c h (dist (T v₁ : X) (T v₂ : X))
                (dist (T u₁ : X) (T v₁ : X)) (dist (T u₂ : X) (T v₂ : X))
                (dist (T v₁ : X) (T u₂ : X)) (dist (T v₂ : X) (T u₁ : X)))) := by
  rw [isGenThetaPhiProximalContraction2_iff]
  refine exists_congr fun θ ↦ exists_congr fun φ ↦
    exists_congr fun a ↦ exists_congr fun b ↦
      exists_congr fun c ↦ exists_congr fun h ↦
        and_congr_right fun hθ ↦ and_congr_right fun hφ ↦
          and_congr_right fun ha ↦ and_congr_right fun hb ↦
            and_congr_right fun hc ↦ and_congr_right fun hh ↦
              and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun u₁ ↦ forall_congr' fun u₂ ↦
    forall_congr' fun v₁ ↦ forall_congr' fun v₂ ↦
      imp_congr_right fun hne ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact theta_le_phi_iff_thetaZeroExt hθ hφ (dist_pos.mpr (Subtype.coe_ne_coe.mpr hne))
    (proximalLinearComb_nonneg ha hb hc hh
      dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg)

end ProximalContractions

section ProximalSequences

/-- A sequence $(u_n)$ in $A$ is a *proximal iteration sequence* for $T : A \to B$ if
$d(u_{n+1}, T u_n) = \mathrm{setInfDist}(A, B)$ for all $n \in \mathbb{N}$. -/
@[nolint defsWithUnderscore]
def IsProximalSeq {X : Type*} [PseudoMetricSpace X] {A B : Set X} (T : A → B)
    (u : ℕ → A) : Prop :=
  ∀ n, dist (u (n + 1) : X) (T (u n) : X) = Metric.setInfDist A B

/-- Unfolding identity for `IsProximalSeq`. -/
theorem isProximalSeq_def {X : Type*} [PseudoMetricSpace X] {A B : Set X} (T : A → B)
    (u : ℕ → A) :
    IsProximalSeq T u =
      (∀ n, dist (u (n + 1) : X) (T (u n) : X) = Metric.setInfDist A B) := by
  rfl

/-- Unfolding characterization for `IsProximalSeq`. -/
@[simp, grind =]
theorem isProximalSeq_iff {X : Type*} [PseudoMetricSpace X] {A B : Set X} {T : A → B}
    {u : ℕ → A} :
    IsProximalSeq T u ↔
      ∀ n, dist (u (n + 1) : X) (T (u n) : X) = Metric.setInfDist A B :=
  Iff.rfl

/-- Consecutive terms of a proximal iteration sequence satisfy
$d(u_{n+1}, T u_n) = \mathrm{setInfDist}(A, B)$. -/
theorem IsProximalSeq.dist_succ_eq {X : Type*} [PseudoMetricSpace X] {A B : Set X} {T : A → B}
    {u : ℕ → A} (hu : IsProximalSeq T u) (n : ℕ) :
    dist (u (n + 1) : X) (T (u n) : X) = Metric.setInfDist A B :=
  hu n

/-- Every shifted term $u_{n+1}$ of a proximal iteration sequence lies in the proximal subset
$A_0$. -/
theorem IsProximalSeq.mem_proximalSubset {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    {T : A → B} {u : ℕ → A} (hu : IsProximalSeq T u) (n : ℕ) :
    (u (n + 1) : X) ∈ Metric.proximalSubset A B :=
  Metric.mem_proximalSubset_iff.mpr ⟨(u (n + 1)).2, (T (u n) : X), (T (u n)).2, hu n⟩

/-- If $T(A_0) \subseteq B_0$, every starting point $u_0 \in A$ with $u_0 \in A_0$ admits a
proximal iteration sequence $u : \mathbb{N} \to A$ with $u(0) = u_0$. -/
theorem exists_isProximalSeq {X : Type*} [PseudoMetricSpace X] {A B : Set X} {T : A → B}
    (hT_prox : ∀ x : A, (x : X) ∈ Metric.proximalSubset A B →
      (T x : X) ∈ Metric.proximalSubset B A)
    {u₀ : A} (hu₀ : (u₀ : X) ∈ Metric.proximalSubset A B) :
    ∃ u : ℕ → A, u 0 = u₀ ∧ IsProximalSeq T u := by
  classical
  have hstep : ∀ x : A, (x : X) ∈ Metric.proximalSubset A B →
      ∃ y : A, (y : X) ∈ Metric.proximalSubset A B ∧
        dist (y : X) (T x : X) = Metric.setInfDist A B := by
    intro x hx
    obtain ⟨y, hy_prox, hdist⟩ := Metric.exists_mem_proximalSubset_of_mem (hT_prox x hx)
    exact ⟨⟨y, Metric.proximalSubset_subset A B hy_prox⟩, hy_prox,
      (dist_comm _ _).trans (hdist.trans (Metric.setInfDist_comm B A))⟩
  let seq : ℕ → {x : A // (x : X) ∈ Metric.proximalSubset A B} :=
    Nat.rec ⟨u₀, hu₀⟩ fun _ prev ↦
      ⟨(hstep prev.1 prev.2).choose, (hstep prev.1 prev.2).choose_spec.1⟩
  refine ⟨fun n ↦ (seq n).1, rfl, isProximalSeq_iff.mpr fun n ↦ ?_⟩
  exact (hstep (seq n).1 (seq n).2).choose_spec.2

end ProximalSequences

section ContractionEngines

private lemma lt_of_thetaZeroExt_le_phi {θ φ : ℝ → ℝ}
    (hθ : IsThetaFunction θ) (hφ : IsPhiFunction φ)
    {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s)
    (hle : thetaZeroExt θ d ≤ φ (thetaZeroExt θ s)) : d < s := by
  by_contra hds
  have hsd : s ≤ d := not_lt.mp hds
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [thetaZeroExt_zero, hφ.map_one] at hle
    linarith [hθ.one_lt_thetaZeroExt hd]
  · have hlt1 : φ (thetaZeroExt θ s) < thetaZeroExt θ s :=
      hφ.apply_lt_self (hθ.one_lt_thetaZeroExt hs_pos)
    have hle2 : thetaZeroExt θ s ≤ thetaZeroExt θ d :=
      hθ.monotoneOn_thetaZeroExt hs hd.le hsd
    linarith

private lemma false_of_thetaZeroExt_le_phi_mul {θ φ : ℝ → ℝ}
    (hθ : IsThetaFunction θ) (hφ : IsPhiFunction φ)
    {c d : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 < d)
    (hle : thetaZeroExt θ d ≤ φ (thetaZeroExt θ (c * d))) : False := by
  have hlt := lt_of_thetaZeroExt_le_phi hθ hφ hd (mul_nonneg hc0 hd.le) hle
  nlinarith

private lemma add_lt_one_of_linearComb_le_one {a b c h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hsum : a + b + c + 2 * h ≤ 1) (hc1 : c ≠ 1) : c + h < 1 := by
  by_contra hge
  have hc : c = 1 := by linarith
  exact hc1 hc

private lemma tendsto_thetaZeroExt {θ : ℝ → ℝ} (hθ : IsThetaFunction θ)
    {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) {L : ℝ} (hL : 0 ≤ L)
    (hd_tend : Tendsto d atTop (nhds L)) :
    Tendsto (fun n ↦ thetaZeroExt θ (d n)) atTop (nhds (thetaZeroExt θ L)) :=
  (hθ.continuousOn_thetaZeroExt.continuousWithinAt hL).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hd_tend (Eventually.of_forall hd))

private lemma tendsto_phi_comp_thetaZeroExt {θ φ : ℝ → ℝ}
    (hθ : IsThetaFunction θ) (hφ : IsPhiFunction φ)
    {R : ℕ → ℝ} (hR : ∀ n, 0 ≤ R n) {L : ℝ} (hL : 0 ≤ L)
    (hR_tend : Tendsto R atTop (nhds L)) :
    Tendsto (fun n ↦ φ (thetaZeroExt θ (R n))) atTop (nhds (φ (thetaZeroExt θ L))) :=
  (hφ.continuousOn.continuousWithinAt (hθ.one_le_thetaZeroExt hL)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_thetaZeroExt hθ hR hL hR_tend)
      (Eventually.of_forall fun n ↦ hθ.one_le_thetaZeroExt (hR n)))

private lemma tendsto_zero_of_theta_le_phi {θ φ : ℝ → ℝ} (hθ : IsThetaFunction θ)
    (hφ : IsPhiFunction φ) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hstep : ∀ n, θ (d (n + 1)) ≤ φ (θ (d n))) : Tendsto d atTop (nhds 0) := by
  have hbound : ∀ n, θ (d n) ≤ (φ^[n]) (θ (d 0)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (hstep k) (hφ.le_of_le (hθ.one_lt (hd k)).le ih)
  have hθ_tend : Tendsto (fun n ↦ θ (d n)) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hφ.tendsto_iterate (hθ.one_lt (hd 0))) (fun n ↦ (hθ.one_lt (hd n)).le) hbound
  exact hθ.tendsto_zero_of_tendsto_one hd hθ_tend

private lemma exists_pair_ge_dist_lt_of_not_cauchySeq {X : Type*} [MetricSpace X] {y : ℕ → X}
    (hnc : ¬ CauchySeq y) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ,
      (∀ k, k ≤ m k ∧ m k < n k) ∧
      (∀ k, ε ≤ dist (y (m k)) (y (n k))) ∧
      (∀ k, dist (y (m k)) (y (n k - 1)) < ε) := by
  classical
  rw [Metric.cauchySeq_iff] at hnc
  push Not at hnc
  obtain ⟨ε, hε, hforall⟩ := hnc
  have hpair : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
      ∃ n : ℕ, m < n ∧ ε ≤ dist (y m) (y n) ∧ dist (y m) (y (n - 1)) < ε := by
    intro k
    obtain ⟨a, ha, b, hb, hab⟩ := hforall k
    have hne : a ≠ b := by
      rintro rfl
      rw [dist_self] at hab
      linarith
    have hex : ∃ m : ℕ, k ≤ m ∧ ∃ n : ℕ, m < n ∧ ε ≤ dist (y m) (y n) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, ha, b, hlt, hab⟩
      · exact ⟨b, hb, a, hgt, by rwa [dist_comm]⟩
    obtain ⟨m, hm, hex_n⟩ := hex
    let n₀ := Nat.find hex_n
    have hn₀_spec : m < n₀ ∧ ε ≤ dist (y m) (y n₀) := Nat.find_spec hex_n
    refine ⟨m, hm, n₀, hn₀_spec.1, hn₀_spec.2, ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hn₀_spec.1) with heq | hlt
    · rw [← heq, dist_self]
      exact hε
    · have hmin := Nat.find_min hex_n
        (Nat.sub_lt (Nat.zero_lt_of_lt hn₀_spec.1) Nat.one_pos)
      push Not at hmin
      exact hmin hlt
  refine ⟨ε, hε, fun k ↦ (hpair k).choose, fun k ↦ (hpair k).choose_spec.2.choose,
    fun k ↦ ⟨(hpair k).choose_spec.1, (hpair k).choose_spec.2.choose_spec.1⟩,
    fun k ↦ (hpair k).choose_spec.2.choose_spec.2.1,
    fun k ↦ (hpair k).choose_spec.2.choose_spec.2.2⟩

private lemma tendsto_proximalLinearComb {a b c h L₁ L₂ L₃ L₄ L₅ : ℝ}
    {f₁ f₂ f₃ f₄ f₅ : ℕ → ℝ}
    (hf₁ : Tendsto f₁ atTop (nhds L₁)) (hf₂ : Tendsto f₂ atTop (nhds L₂))
    (hf₃ : Tendsto f₃ atTop (nhds L₃)) (hf₄ : Tendsto f₄ atTop (nhds L₄))
    (hf₅ : Tendsto f₅ atTop (nhds L₅)) :
    Tendsto (fun n ↦ proximalLinearComb a b c h (f₁ n) (f₂ n) (f₃ n) (f₄ n) (f₅ n))
      atTop (nhds (proximalLinearComb a b c h L₁ L₂ L₃ L₄ L₅)) := by
  simp only [proximalLinearComb_apply]
  exact ((((tendsto_const_nhds (x := a)).mul hf₁).add
    ((tendsto_const_nhds (x := b)).mul hf₂)).add
    ((tendsto_const_nhds (x := c)).mul hf₃)).add
    ((tendsto_const_nhds (x := h)).mul (hf₄.add hf₅))

private lemma dist_squeeze_tendsto {ε : ℝ} {f g h₁ h₂ : ℕ → ℝ}
    (hf : Tendsto f atTop (nhds ε))
    (hh₁ : Tendsto h₁ atTop (nhds 0))
    (hh₂ : Tendsto h₂ atTop (nhds 0))
    (hlow : ∀ k, f k - h₁ k - h₂ k ≤ g k)
    (hhigh : ∀ k, g k ≤ f k + h₁ k + h₂ k) :
    Tendsto g atTop (nhds ε) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hlow hhigh
  · simpa using (hf.sub hh₁).sub hh₂
  · simpa using (hf.add hh₁).add hh₂

private lemma cauchySeq_of_four_point_const_step {X : Type*} [MetricSpace X]
    {θ φ : ℝ → ℝ} {a b c h : ℝ}
    (hθ : IsThetaFunction θ) (hφ : IsPhiFunction φ)
    (hc : 0 ≤ c) (hh : 0 ≤ h) (hsum : a + b + c + 2 * h ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    {y : ℕ → X}
    (hstep : ∀ i j : ℕ, y (i + 1) ≠ y (j + 1) →
      thetaZeroExt θ (dist (y (i + 1)) (y (j + 1))) ≤
        φ (thetaZeroExt θ (proximalLinearComb a b c h
          (dist (y i) (y j)) (dist (y (i + 1)) (y i))
          (dist (y (j + 1)) (y j)) (dist (y i) (y (j + 1)))
          (dist (y j) (y (i + 1))))))
    {n₀ : ℕ} (hn₀ : y n₀ = y (n₀ + 1)) :
    CauchySeq y := by
  have hconst : ∀ k : ℕ, y (n₀ + k) = y (n₀ + k + 1) := fun k ↦ by
    induction k with
    | zero => simpa using hn₀
    | succ m ih =>
      by_contra hne
      have hne' : y (n₀ + m) ≠ y (n₀ + m + 1 + 1) := by
        rw [ih]
        simpa [Nat.add_assoc] using hne
      have hcontr := hstep (n₀ + m) (n₀ + m + 1) (by simpa [Nat.add_assoc] using hne)
      rw [← ih] at hcontr
      have hsimp : proximalLinearComb a b c h (dist (y (n₀ + m)) (y (n₀ + m)))
          (dist (y (n₀ + m)) (y (n₀ + m)))
          (dist (y (n₀ + m + 1 + 1)) (y (n₀ + m)))
          (dist (y (n₀ + m)) (y (n₀ + m + 1 + 1)))
          (dist (y (n₀ + m)) (y (n₀ + m))) =
          (c + h) * dist (y (n₀ + m)) (y (n₀ + m + 1 + 1)) := by
        rw [proximalLinearComb_apply, dist_self, dist_comm (y (n₀ + m + 1 + 1)) (y (n₀ + m))]
        ring
      rw [hsimp] at hcontr
      exact false_of_thetaZeroExt_le_phi_mul hθ hφ (by linarith) (by linarith)
        (dist_pos.mpr hne') hcontr
  have heq_n₀ : ∀ k : ℕ, y (n₀ + k) = y n₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, ← hconst m, ih]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  refine ⟨n₀, fun m hm n hn ↦ ?_⟩
  have hm' : y m = y n₀ := by
    rw [show m = n₀ + (m - n₀) from (Nat.add_sub_of_le hm).symm]
    exact heq_n₀ (m - n₀)
  have hn' : y n = y n₀ := by
    rw [show n = n₀ + (n - n₀) from (Nat.add_sub_of_le hn).symm]
    exact heq_n₀ (n - n₀)
  change dist (y m) (y n) < ε
  rw [hm', hn', dist_self]
  exact hε

private lemma four_point_dist_succ_tendsto_zero {X : Type*} [MetricSpace X]
    {θ φ : ℝ → ℝ} {a b c h : ℝ}
    (hθ : IsThetaFunction θ) (hφ : IsPhiFunction φ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hsum : a + b + c + 2 * h ≤ 1) (hc1 : c ≠ 1)
    {y : ℕ → X} (hne : ∀ n : ℕ, y n ≠ y (n + 1))
    (hstep : ∀ i j : ℕ, y (i + 1) ≠ y (j + 1) →
      thetaZeroExt θ (dist (y (i + 1)) (y (j + 1))) ≤
        φ (thetaZeroExt θ (proximalLinearComb a b c h
          (dist (y i) (y j)) (dist (y (i + 1)) (y i))
          (dist (y (j + 1)) (y j)) (dist (y i) (y (j + 1)))
          (dist (y j) (y (i + 1)))))) :
    Tendsto (fun n ↦ dist (y n) (y (n + 1))) atTop (nhds 0) := by
  let d : ℕ → ℝ := fun n ↦ dist (y n) (y (n + 1))
  have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ dist_pos.mpr (hne n)
  have hch_lt : c + h < 1 := add_lt_one_of_linearComb_le_one ha hb hh hsum hc1
  have hθ_step : ∀ n : ℕ, θ (d (n + 1)) ≤ φ (θ (d n)) := fun n ↦ by
    let R := proximalLinearComb a b c h (dist (y n) (y (n + 1)))
      (dist (y (n + 1)) (y n)) (dist (y (n + 2)) (y (n + 1)))
      (dist (y n) (y (n + 2))) (dist (y (n + 1)) (y (n + 1)))
    have hR_nonneg : 0 ≤ R := proximalLinearComb_nonneg ha hb hc hh
      dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
    have hcontr : thetaZeroExt θ (d (n + 1)) ≤ φ (thetaZeroExt θ R) :=
      hstep n (n + 1) (hne (n + 1))
    have hR_lt : d (n + 1) < R :=
      lt_of_thetaZeroExt_le_phi hθ hφ (hd_pos (n + 1)) hR_nonneg hcontr
    have htri : dist (y n) (y (n + 2)) ≤ d n + d (n + 1) :=
      dist_triangle (y n) (y (n + 1)) (y (n + 2))
    have hR_upper : R ≤ (a + b + h) * d n + (c + h) * d (n + 1) := by
      have h1 : R = a * d n + b * d n + c * d (n + 1) + h * dist (y n) (y (n + 2)) := by
        simp only [R, proximalLinearComb_apply, d, dist_self, add_zero,
          dist_comm (y (n + 1)) (y n), dist_comm (y (n + 2)) (y (n + 1))]
      nlinarith
    have hd_succ_lt : d (n + 1) < d n := by
      have hmul1 : (1 - (c + h)) * d (n + 1) < (a + b + h) * d n := by linarith
      have hmul2 : (a + b + h) * d n ≤ (1 - (c + h)) * d n := by nlinarith [hd_pos n]
      exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hmul1 hmul2) (sub_pos.mpr hch_lt).le
    have hR_le : R ≤ d n := by nlinarith [hd_pos n]
    have hθ_le : thetaZeroExt θ R ≤ thetaZeroExt θ (d n) :=
      hθ.monotoneOn_thetaZeroExt hR_nonneg (hd_pos n).le hR_le
    have hφ_le : φ (thetaZeroExt θ R) ≤ φ (thetaZeroExt θ (d n)) :=
      hφ.le_of_le (hθ.one_le_thetaZeroExt hR_nonneg) hθ_le
    have hcomb := le_trans hcontr hφ_le
    rwa [thetaZeroExt_of_pos (hd_pos (n + 1)), thetaZeroExt_of_pos (hd_pos n)] at hcomb
  exact tendsto_zero_of_theta_le_phi hθ hφ hd_pos hθ_step

/-- Four-point $\theta$-$\phi$ contraction Cauchy sequence engine on metric spaces. -/
theorem cauchySeq_of_four_point_thetaPhi {X : Type*} [MetricSpace X]
    {θ φ : ℝ → ℝ} {a b c h : ℝ}
    (hθ : IsThetaFunction θ) (hφ : IsPhiFunction φ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hsum : a + b + c + 2 * h ≤ 1) (hc1 : c ≠ 1)
    {y : ℕ → X}
    (hstep : ∀ i j : ℕ, y (i + 1) ≠ y (j + 1) →
      thetaZeroExt θ (dist (y (i + 1)) (y (j + 1))) ≤
        φ (thetaZeroExt θ (proximalLinearComb a b c h
          (dist (y i) (y j)) (dist (y (i + 1)) (y i))
          (dist (y (j + 1)) (y j)) (dist (y i) (y (j + 1)))
          (dist (y j) (y (i + 1)))))) :
    CauchySeq y := by
  by_cases hzero : ∃ n₀ : ℕ, y n₀ = y (n₀ + 1)
  · obtain ⟨n₀, hn₀⟩ := hzero
    exact cauchySeq_of_four_point_const_step hθ hφ hc hh hsum ha hb hstep hn₀
  · push Not at hzero
    have hd_tend : Tendsto (fun n ↦ dist (y n) (y (n + 1))) atTop (nhds 0) :=
      four_point_dist_succ_tendsto_zero hθ hφ ha hb hc hh hsum hc1 hzero hstep
    by_contra hnc
    obtain ⟨ε, hε, m, n, hmn, hge, hlt⟩ := exists_pair_ge_dist_lt_of_not_cauchySeq hnc
    let d : ℕ → ℝ := fun k ↦ dist (y k) (y (k + 1))
    have hm_tend : Tendsto m atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hmn k).1) tendsto_id
    have hn_pred_tend : Tendsto (fun k ↦ n k - 1) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ le_trans (hmn k).1 (Nat.le_sub_one_of_lt (hmn k).2)) tendsto_id
    have hn_tend : Tendsto n atTop atTop :=
      tendsto_atTop_mono (fun k ↦ le_trans (hmn k).1 (hmn k).2.le) tendsto_id
    have hdm : Tendsto (fun k ↦ d (m k)) atTop (nhds 0) := hd_tend.comp hm_tend
    have hdn_pred : Tendsto (fun k ↦ d (n k - 1)) atTop (nhds 0) := hd_tend.comp hn_pred_tend
    have hdn : Tendsto (fun k ↦ d (n k)) atTop (nhds 0) := hd_tend.comp hn_tend
    have hdist_mn : Tendsto (fun k ↦ dist (y (m k)) (y (n k))) atTop (nhds ε) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hdn_pred) hge fun k ↦ ?_
      have hsucc : n k - 1 + 1 = n k := Nat.sub_add_cancel (Nat.zero_lt_of_lt (hmn k).2)
      calc dist (y (m k)) (y (n k))
          ≤ dist (y (m k)) (y (n k - 1)) + dist (y (n k - 1)) (y (n k)) := dist_triangle _ _ _
        _ ≤ ε + d (n k - 1) := by
          gcongr
          · exact (hlt k).le
          · simp [d, hsucc]
    have hdist_mn1 : Tendsto (fun k ↦ dist (y (m k)) (y (n k + 1))) atTop (nhds ε) := by
      refine dist_squeeze_tendsto hdist_mn hdn tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
      · have htri := dist_triangle (y (m k)) (y (n k + 1)) (y (n k))
        rw [dist_comm (y (n k + 1)) (y (n k))] at htri
        linarith
      · have htri := dist_triangle (y (m k)) (y (n k)) (y (n k + 1))
        linarith
    have hdist_nm1 : Tendsto (fun k ↦ dist (y (n k)) (y (m k + 1))) atTop (nhds ε) := by
      refine dist_squeeze_tendsto hdist_mn hdm tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
      · have htri := dist_triangle (y (m k)) (y (m k + 1)) (y (n k))
        rw [dist_comm (y (m k + 1)) (y (n k))] at htri
        linarith
      · have htri := dist_triangle (y (m k + 1)) (y (m k)) (y (n k))
        rw [dist_comm (y (n k)) (y (m k + 1))]
        rw [dist_comm (y (m k + 1)) (y (m k))] at htri
        linarith
    have hdist_succ : Tendsto (fun k ↦ dist (y (m k + 1)) (y (n k + 1))) atTop (nhds ε) := by
      refine dist_squeeze_tendsto hdist_mn hdm hdn (fun k ↦ ?_) (fun k ↦ ?_)
      · have htri1 := dist_triangle (y (m k)) (y (m k + 1)) (y (n k))
        have htri2 := dist_triangle (y (m k + 1)) (y (n k + 1)) (y (n k))
        rw [dist_comm (y (n k + 1)) (y (n k))] at htri2
        linarith
      · have htri1 := dist_triangle (y (m k + 1)) (y (m k)) (y (n k + 1))
        have htri2 := dist_triangle (y (m k)) (y (n k)) (y (n k + 1))
        rw [dist_comm (y (m k + 1)) (y (m k))] at htri1
        linarith
    let R : ℕ → ℝ := fun k ↦ proximalLinearComb a b c h
      (dist (y (m k)) (y (n k))) (dist (y (m k + 1)) (y (m k)))
      (dist (y (n k + 1)) (y (n k))) (dist (y (m k)) (y (n k + 1)))
      (dist (y (n k)) (y (m k + 1)))
    have hR_nonneg : ∀ k, 0 ≤ R k := fun k ↦
      proximalLinearComb_nonneg ha hb hc hh
        dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
    have hdm_comm : Tendsto (fun k ↦ dist (y (m k + 1)) (y (m k))) atTop (nhds 0) := by
      simpa only [dist_comm] using hdm
    have hdn_comm : Tendsto (fun k ↦ dist (y (n k + 1)) (y (n k))) atTop (nhds 0) := by
      simpa only [dist_comm] using hdn
    have hR_tend : Tendsto R atTop (nhds ((a + 2 * h) * ε)) := by
      have hcomb := tendsto_proximalLinearComb (a := a) (b := b) (c := c) (h := h)
        hdist_mn hdm_comm hdn_comm hdist_mn1 hdist_nm1
      rwa [show proximalLinearComb a b c h ε 0 0 ε ε = (a + 2 * h) * ε by
        rw [proximalLinearComb_apply]; ring] at hcomb
    have hev_le : ∀ᶠ k in atTop,
        thetaZeroExt θ (dist (y (m k + 1)) (y (n k + 1))) ≤ φ (thetaZeroExt θ (R k)) := by
      filter_upwards [hdist_succ.eventually (lt_mem_nhds hε)] with k hk
      exact hstep (m k) (n k) (dist_pos.mp hk)
    have hlim : thetaZeroExt θ ε ≤ φ (thetaZeroExt θ ((a + 2 * h) * ε)) :=
      le_of_tendsto_of_tendsto
        (tendsto_thetaZeroExt hθ (fun _ ↦ dist_nonneg) hε.le hdist_succ)
        (tendsto_phi_comp_thetaZeroExt hθ hφ hR_nonneg (by positivity) hR_tend) hev_le
    exact false_of_thetaZeroExt_le_phi_mul hθ hφ (by linarith) (by linarith) hε hlim

/-- Every proximal iteration sequence of a generalized $\theta$-$\phi$-proximal contraction of
the first kind on a metric space is a Cauchy sequence. -/
theorem isProximalSeq_cauchySeq_of_contraction1 {X : Type*} [MetricSpace X]
    {A B : Set X} {T : A → B}
    (hT : IsGenThetaPhiProximalContraction1 T)
    {u : ℕ → A} (hu : IsProximalSeq T u) :
    CauchySeq u := by
  obtain ⟨θ, φ, a, b, c, h, hθ, hφ, ha, hb, hc, hh, hsum, hc1, hcontr⟩ :=
    isGenThetaPhiProximalContraction1_iff_thetaZeroExt.mp hT
  refine cauchySeq_of_four_point_thetaPhi hθ hφ ha hb hc hh hsum hc1 fun i j hij ↦ ?_
  simpa only [Subtype.dist_eq] using
    hcontr (u (i + 1)) (u (j + 1)) (u i) (u j) hij (hu.dist_succ_eq i) (hu.dist_succ_eq j)

/-- For any proximal iteration sequence $(u_n)$ of a generalized $\theta$-$\phi$-proximal
contraction of the second kind on a metric space, the image sequence $(T u_n)$ is Cauchy. -/
theorem isProximalSeq_image_cauchySeq_of_contraction2 {X : Type*} [MetricSpace X]
    {A B : Set X} {T : A → B}
    (hT : IsGenThetaPhiProximalContraction2 T)
    {u : ℕ → A} (hu : IsProximalSeq T u) :
    CauchySeq (fun n ↦ T (u n)) := by
  obtain ⟨θ, φ, a, b, c, h, hθ, hφ, ha, hb, hc, hh, hsum, hc1, hcontr⟩ :=
    isGenThetaPhiProximalContraction2_iff_thetaZeroExt.mp hT
  refine cauchySeq_of_four_point_thetaPhi hθ hφ ha hb hc hh hsum hc1
    (y := fun n ↦ T (u n)) fun i j hij ↦ ?_
  simpa only [Subtype.dist_eq] using
    hcontr (u (i + 1)) (u (j + 1)) (u i) (u j) hij (hu.dist_succ_eq i) (hu.dist_succ_eq j)

/-- Under the weak $P$-property, every proximal iteration sequence of a generalized
$\theta$-$\phi$-proximal contraction of the second kind on a metric space is Cauchy. -/
theorem isProximalSeq_cauchySeq_of_contraction2_of_weakPProperty {X : Type*} [MetricSpace X]
    {A B : Set X} {T : A → B}
    (hT : IsGenThetaPhiProximalContraction2 T)
    (hwp : Metric.HasWeakPProperty A B)
    {u : ℕ → A} (hu : IsProximalSeq T u) :
    CauchySeq u := by
  have hTu : CauchySeq (fun n ↦ T (u n)) := isProximalSeq_image_cauchySeq_of_contraction2 hT hu
  rw [Metric.cauchySeq_iff] at hTu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hTu ε hε
  refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hle : dist (u (m' + 1) : X) (u (n' + 1) : X) ≤
      dist (T (u m') : X) (T (u n') : X) :=
    hwp.dist_le (u (m' + 1)).2 (T (u m')).2 (hu.dist_succ_eq m')
      (u (n' + 1)).2 (T (u n')).2 (hu.dist_succ_eq n')
  simpa only [Subtype.dist_eq] using lt_of_le_of_lt hle (hN m' (by omega) n' (by omega))

/-- If a proximal iteration sequence $(u_n)$ of a generalized $\theta$-$\phi$-proximal
contraction of the first kind converges to $u^* \in A$ and some $t \in A$ satisfies
$d(t, T u^*) = \mathrm{setInfDist}(A, B)$, then $u^*$ is a best proximity point of $T$. -/
theorem isBestProximityPoint_of_tendsto_of_contraction1 {X : Type*} [MetricSpace X]
    {A B : Set X} {T : A → B}
    (hT : IsGenThetaPhiProximalContraction1 T)
    {u : ℕ → A} (hu : IsProximalSeq T u)
    {u_star : A} (hu_tend : Tendsto u atTop (nhds u_star))
    (ht : ∃ t : A, dist (t : X) (T u_star : X) = Metric.setInfDist A B) :
    Metric.IsBestProximityPoint A B T u_star := by
  obtain ⟨t, ht_dist⟩ := ht
  have htu : t = u_star := by
    by_contra hne
    obtain ⟨θ, φ, a, b, c, h, hθ, hφ, ha, hb, hc, hh, _, _, hcontr⟩ :=
      isGenThetaPhiProximalContraction1_iff_thetaZeroExt.mp hT
    have hu_coe : Tendsto (fun n ↦ (u n : X)) atTop (nhds (u_star : X)) :=
      tendsto_subtype_rng.mp hu_tend
    have hu_succ : Tendsto (fun n ↦ (u (n + 1) : X)) atTop (nhds (u_star : X)) :=
      hu_coe.comp (tendsto_add_atTop_nat 1)
    have hd_tend : Tendsto (fun n ↦ dist (t : X) (u (n + 1) : X)) atTop
        (nhds (dist (t : X) (u_star : X))) :=
      tendsto_const_nhds.dist hu_succ
    let R : ℕ → ℝ := fun n ↦ proximalLinearComb a b c h
      (dist (u_star : X) (u n : X)) (dist (t : X) (u_star : X))
      (dist (u (n + 1) : X) (u n : X)) (dist (u_star : X) (u (n + 1) : X))
      (dist (u n : X) (t : X))
    have hR_nonneg : ∀ n, 0 ≤ R n := fun n ↦
      proximalLinearComb_nonneg ha hb hc hh
        dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
    have hR_tend : Tendsto R atTop (nhds ((b + h) * dist (t : X) (u_star : X))) := by
      have h1 : Tendsto (fun n ↦ dist (u_star : X) (u n : X)) atTop (nhds 0) := by
        simpa [dist_self] using (tendsto_const_nhds (x := (u_star : X))).dist hu_coe
      have h2 : Tendsto (fun n ↦ dist (u (n + 1) : X) (u n : X)) atTop (nhds 0) := by
        simpa [dist_self] using hu_succ.dist hu_coe
      have h3 : Tendsto (fun n ↦ dist (u_star : X) (u (n + 1) : X)) atTop (nhds 0) := by
        simpa [dist_self] using (tendsto_const_nhds (x := (u_star : X))).dist hu_succ
      have h4 : Tendsto (fun n ↦ dist (u n : X) (t : X)) atTop
          (nhds (dist (t : X) (u_star : X))) := by
        simpa [dist_comm] using hu_coe.dist (tendsto_const_nhds (x := (t : X)))
      have hcomb := tendsto_proximalLinearComb (a := a) (b := b) (c := c) (h := h)
        h1 (tendsto_const_nhds (x := dist (t : X) (u_star : X))) h2 h3 h4
      rwa [show proximalLinearComb a b c h 0 (dist (t : X) (u_star : X)) 0 0
          (dist (t : X) (u_star : X)) = (b + h) * dist (t : X) (u_star : X) by
        rw [proximalLinearComb_apply]; ring] at hcomb
    have hev_le : ∀ᶠ n in atTop,
        thetaZeroExt θ (dist (t : X) (u (n + 1) : X)) ≤ φ (thetaZeroExt θ (R n)) := by
      have hpos_tu : 0 < dist (t : X) (u_star : X) :=
        dist_pos.mpr (Subtype.coe_ne_coe.mpr hne)
      filter_upwards [hd_tend.eventually (lt_mem_nhds hpos_tu)] with n hn
      exact hcontr t (u (n + 1)) u_star (u n)
        (Subtype.coe_ne_coe.mp (dist_pos.mp hn)) ht_dist (hu.dist_succ_eq n)
    have hlim : thetaZeroExt θ (dist (t : X) (u_star : X)) ≤
        φ (thetaZeroExt θ ((b + h) * dist (t : X) (u_star : X))) :=
      le_of_tendsto_of_tendsto
        (tendsto_thetaZeroExt hθ (fun _ ↦ dist_nonneg) dist_nonneg hd_tend)
        (tendsto_phi_comp_thetaZeroExt hθ hφ hR_nonneg (by positivity) hR_tend) hev_le
    exact false_of_thetaZeroExt_le_phi_mul hθ hφ (by linarith) (by linarith)
      (dist_pos.mpr (Subtype.coe_ne_coe.mpr hne)) hlim
  rw [htu] at ht_dist
  exact Metric.isBestProximityPoint_iff.mpr ht_dist

/-- A generalized $\theta$-$\phi$-proximal contraction of the first kind on a metric space has
at most one best proximity point. -/
theorem eq_of_isBestProximityPoint_of_contraction1 {X : Type*} [MetricSpace X]
    {A B : Set X} {T : A → B}
    (hT : IsGenThetaPhiProximalContraction1 T)
    {z u : A} (hz : Metric.IsBestProximityPoint A B T z)
    (hu : Metric.IsBestProximityPoint A B T u) :
    z = u := by
  by_contra hne
  obtain ⟨θ, φ, a, b, c, h, hθ, hφ, ha, hb, hc, hh, _, _, hcontr⟩ :=
    isGenThetaPhiProximalContraction1_iff_thetaZeroExt.mp hT
  have hle := hcontr z u z u hne
    (Metric.isBestProximityPoint_iff.mp hz) (Metric.isBestProximityPoint_iff.mp hu)
  have hsimp : proximalLinearComb a b c h (dist (z : X) (u : X))
      (dist (z : X) (z : X)) (dist (u : X) (u : X))
      (dist (z : X) (u : X)) (dist (u : X) (z : X)) =
      (a + 2 * h) * dist (z : X) (u : X) := by
    rw [proximalLinearComb_apply, dist_self, dist_self, dist_comm (u : X) (z : X)]
    ring
  rw [hsimp] at hle
  exact false_of_thetaZeroExt_le_phi_mul hθ hφ (by linarith) (by linarith)
    (dist_pos.mpr (Subtype.coe_ne_coe.mpr hne)) hle

/-- Any two best proximity points of a generalized $\theta$-$\phi$-proximal contraction of the
second kind on a metric space have equal images under $T$. -/
theorem apply_eq_of_isBestProximityPoint_of_contraction2 {X : Type*} [MetricSpace X]
    {A B : Set X} {T : A → B}
    (hT : IsGenThetaPhiProximalContraction2 T)
    {z u : A} (hz : Metric.IsBestProximityPoint A B T z)
    (hu : Metric.IsBestProximityPoint A B T u) :
    T z = T u := by
  by_contra hne
  obtain ⟨θ, φ, a, b, c, h, hθ, hφ, ha, hb, hc, hh, _, _, hcontr⟩ :=
    isGenThetaPhiProximalContraction2_iff_thetaZeroExt.mp hT
  have hle := hcontr z u z u hne
    (Metric.isBestProximityPoint_iff.mp hz) (Metric.isBestProximityPoint_iff.mp hu)
  have hsimp : proximalLinearComb a b c h (dist (T z : X) (T u : X))
      (dist (T z : X) (T z : X)) (dist (T u : X) (T u : X))
      (dist (T z : X) (T u : X)) (dist (T u : X) (T z : X)) =
      (a + 2 * h) * dist (T z : X) (T u : X) := by
    rw [proximalLinearComb_apply, dist_self, dist_self, dist_comm (T u : X) (T z : X)]
    ring
  rw [hsimp] at hle
  exact false_of_thetaZeroExt_le_phi_mul hθ hφ (by linarith) (by linarith)
    (dist_pos.mpr (Subtype.coe_ne_coe.mpr hne)) hle

/-- Under the weak $P$-property, a generalized $\theta$-$\phi$-proximal contraction of the second
kind on a metric space has at most one best proximity point. -/
theorem eq_of_isBestProximityPoint_of_contraction2 {X : Type*} [MetricSpace X]
    {A B : Set X} {T : A → B}
    (hT : IsGenThetaPhiProximalContraction2 T)
    (hwp : Metric.HasWeakPProperty A B)
    {z u : A} (hz : Metric.IsBestProximityPoint A B T z)
    (hu : Metric.IsBestProximityPoint A B T u) :
    z = u := by
  have hTz : T z = T u := apply_eq_of_isBestProximityPoint_of_contraction2 hT hz hu
  have hle : dist (z : X) (u : X) ≤ dist (T z : X) (T u : X) :=
    hwp.dist_le z.2 (T z).2 (Metric.isBestProximityPoint_iff.mp hz)
      u.2 (T u).2 (Metric.isBestProximityPoint_iff.mp hu)
  rw [hTz, dist_self] at hle
  exact Subtype.ext (dist_le_zero.mp hle)

end ContractionEngines

end Papers.arxiv_2309_08606
