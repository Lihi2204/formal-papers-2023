module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu, Cristina Maria Pacurar,
   "Some remarks on expansive mappings in metric spaces", arXiv:2307.04524,
   https://arxiv.org/abs/2307.04524, DOI: https://doi.org/10.37193/CJM.2024.03.11. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.Expansive
public import PaperLib.Topology.FixedPoint.ExpansiveBase
public import PaperLib.Topology.FixedPoint.WeakContraction

import PaperLib.Topology.FixedPoint.MinExpansive
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Preliminaries on Expansive and Ordered Fixed-Point Theory (`arXiv:2307.04524`, Section 1)

This module formalizes Section 1 ("Introduction and preliminaries") of Ovidiu Popescu and Cristina
Maria Păcurar, *Some remarks on expansive mappings in metric spaces* (`arXiv:2307.04524`), in
standard Lean axioms. It packages Sessa's coincidence point notions, Jungck's weak
compatibility, Wang et al.'s $q$-expansive fixed-point theorem, Ran and Reurings's monotone
contraction fixed-point theorem, the Jleli–Samet control-function class $\Theta$, Górnicki's
right-inverse lemma, regular ordered metric spaces, Yeşilkaya and Aydın's $\theta$-expansive
fixed-point and common fixed-point theorems, and Popescu's non-Cauchy subsequence extraction
lemma.

## Main declarations

- `Papers.arxiv_2307_04524.IsCoincidencePoint`, `Papers.arxiv_2307_04524.IsCoincidence`,
  `Papers.arxiv_2307_04524.weaklyCompatible_iff_coincidence`: Sessa (1982) coincidence points and
  coincidences, and bridge to Jungck (1986) weak compatibility (`Function.WeaklyCompatible`).
- `Papers.arxiv_2307_04524.wang_theorem`: Wang et al. (1984) unique fixed-point theorem for
  surjective $q$-expansive mappings ($q > 1$).
- `Papers.arxiv_2307_04524.ranReurings_theorem`: Ran and Reurings (2004) monotone fixed-point
  theorem on complete partially ordered metric spaces.
- `Papers.arxiv_2307_04524.thetaClass_iff`,
  `Papers.arxiv_2307_04524.gornicki_rightInverse_lemma`,
  `Papers.arxiv_2307_04524.regularOrderedSpace_iff`: Jleli–Samet (2014) class $\Theta$,
  Górnicki (2017) right-inverse lemma, and regular ordered metric spaces.
- `Papers.arxiv_2307_04524.yesilkaya_theorem_1_3`,
  `Papers.arxiv_2307_04524.yesilkaya_theorem_1_4`,
  `Papers.arxiv_2307_04524.yesilkaya_theorem_1_5`: Yeşilkaya and Aydın (2020)
  $\theta$-expansive fixed-point and weakly compatible common fixed-point theorems.
- `Papers.arxiv_2307_04524.popescu_lemma`: Popescu (2021) non-Cauchy subsequence extraction
  lemma.

## Source correspondence

All references below correspond to `main.tex`, Section 1
(lines 70–160):

- Lines 76–78 (Sessa coincidence definition): `IsCoincidencePoint`, `isCoincidencePoint_def`,
  `isCoincidencePoint_iff`, `IsCoincidence`, `isCoincidence_def`, `isCoincidence_iff`.
- Lines 80–82 (Jungck weak compatibility definition): `weaklyCompatible_iff_coincidence`.
- Lines 84–88 (Wang et al. theorem): `wang_theorem`.
- Lines 92–97 (Ran–Reurings theorem): `ranReurings_theorem`.
- Lines 99–106 (Jleli–Samet class $\Theta$): `thetaClass_iff`.
- Lines 110–112 (Górnicki lemma): `gornicki_rightInverse_lemma`.
- Line 114 (regular ordered metric space): `regularOrderedSpace_iff`.
- Lines 118–130: `yesilkaya_theorem_1_3`.
- Lines 132–137: `yesilkaya_theorem_1_4`.
- Lines 143–148: `yesilkaya_theorem_1_5`.
- Lines 155–159: `popescu_lemma`.
-/

@[expose] public section

namespace Papers.arxiv_2307_04524

section CoincidenceAndCompatibility

/-- A point $x \in M$ is a *coincidence point* of two self-mappings $U, V : M \to M$ if
$U x = V x$ (Sessa, 1982). -/
def IsCoincidencePoint {M : Type*} (U V : M → M) (x : M) : Prop :=
  U x = V x

/-- Unfolding identity for `IsCoincidencePoint`. -/
lemma isCoincidencePoint_def {M : Type*} (U V : M → M) (x : M) :
    IsCoincidencePoint U V x = (U x = V x) :=
  rfl

/-- Unfolding characterization of `IsCoincidencePoint`. -/
@[simp, grind =]
lemma isCoincidencePoint_iff {M : Type*} {U V : M → M} {x : M} :
    IsCoincidencePoint U V x ↔ U x = V x :=
  Iff.rfl

/-- Symmetry of `IsCoincidencePoint` in the two self-mappings. -/
lemma isCoincidencePoint_comm {M : Type*} {U V : M → M} {x : M} :
    IsCoincidencePoint U V x ↔ IsCoincidencePoint V U x :=
  eq_comm

/-- An element $w \in M$ is a *coincidence* of $U, V : M \to M$ if there exists $x \in M$ such
that $U x = V x = w$ (Sessa, 1982). -/
def IsCoincidence {M : Type*} (U V : M → M) (w : M) : Prop :=
  ∃ x, U x = V x ∧ U x = w

/-- Unfolding identity for `IsCoincidence`. -/
lemma isCoincidence_def {M : Type*} (U V : M → M) (w : M) :
    IsCoincidence U V w = ∃ x, U x = V x ∧ U x = w :=
  rfl

/-- Unfolding characterization of `IsCoincidence`. -/
@[grind =]
lemma isCoincidence_iff {M : Type*} {U V : M → M} {w : M} :
    IsCoincidence U V w ↔ ∃ x, U x = V x ∧ U x = w :=
  Iff.rfl

/-- Symmetry of `IsCoincidence` in the two self-mappings. -/
lemma isCoincidence_comm {M : Type*} {U V : M → M} {w : M} :
    IsCoincidence U V w ↔ IsCoincidence V U w :=
  exists_congr fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩⟩

/-- Every coincidence point $x$ of $U$ and $V$ produces the coincidence $U x$. -/
lemma IsCoincidencePoint.isCoincidence {M : Type*} {U V : M → M} {x : M}
    (hx : IsCoincidencePoint U V x) : IsCoincidence U V (U x) :=
  ⟨x, hx, rfl⟩

/-- Jungck (1986) weak compatibility characterized via coincidence points: two self-mappings
$U, V : M \to M$ are weakly compatible if and only if they commute at every coincidence point. -/
theorem weaklyCompatible_iff_coincidence {M : Type*} {U V : M → M} :
    Function.WeaklyCompatible U V ↔ ∀ z, IsCoincidencePoint U V z → U (V z) = V (U z) :=
  Iff.rfl

end CoincidenceAndCompatibility

section ClassicalFixedPointResults

/-- Wang et al. (1984) expansive fixed-point theorem: every surjective $q$-expansive
self-mapping ($q > 1$) on a nonempty complete metric space has a unique fixed point. -/
theorem wang_theorem {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    {U : M → M} {q : ℝ} (hsurj : Function.Surjective U) (hq : 1 < q)
    (hexp : ∀ x z : M, q * dist x z ≤ dist (U x) (U z)) :
    ∃! p : M, Function.IsFixedPt U p :=
  IsExpansiveWith.existsUnique_fixedPt ⟨hq, hexp⟩ hsurj

/-- Ran and Reurings (2004) monotone fixed-point theorem on a complete partially ordered metric
space: a continuous monotone self-mapping $U$ that contracts distances on comparable pairs
($d(U x, U y) \le L \, d(x, y)$ for $x \le y$ with $0 \le L < 1$) and satisfies $x_0 \le U x_0$
for some $x_0 \in M$ admits a fixed point. -/
theorem ranReurings_theorem {M : Type*} [MetricSpace M] [CompleteSpace M] [PartialOrder M]
    {U : M → M} (hmono : Monotone U) (x₀ : M) (hx₀ : x₀ ≤ U x₀) {L : ℝ}
    (hL0 : 0 ≤ L) (hL1 : L < 1) (hcontr : ∀ x y : M, x ≤ y → dist (U x) (U y) ≤ L * dist x y)
    (hcont : Continuous U) : ∃ p : M, Function.IsFixedPt U p := by
  let x : ℕ → M := fun n ↦ U^[n] x₀
  have hle_step : ∀ n : ℕ, x n ≤ x (n + 1) := fun n ↦ by
    induction n with
    | zero => simpa [x] using hx₀
    | succ k ih => simpa only [x, Function.iterate_succ_apply'] using hmono ih
  have hdist_le : ∀ n : ℕ, dist (x n) (x (n + 1)) ≤ dist x₀ (U x₀) * L ^ n := fun n ↦ by
    induction n with
    | zero => simp [x]
    | succ k ih =>
      calc dist (x (k + 1)) (x (k + 2))
          = dist (U (x k)) (U (x (k + 1))) := by
            simp only [x, Function.iterate_succ_apply']
        _ ≤ L * dist (x k) (x (k + 1)) := hcontr (x k) (x (k + 1)) (hle_step k)
        _ ≤ L * (dist x₀ (U x₀) * L ^ k) := mul_le_mul_of_nonneg_left ih hL0
        _ = dist x₀ (U x₀) * L ^ (k + 1) := by ring
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric L (dist x₀ (U x₀)) hL1 hdist_le)
  exact ⟨p, isFixedPt_of_tendsto_iterate hp hcont.continuousAt⟩

end ClassicalFixedPointResults

section ControlClassesAndOrderTools

open Filter Set
open scoped Topology

/-- Characterization of the Jleli–Samet (2014) control-function class $\Theta$. -/
theorem thetaClass_iff {θ : ℝ → ℝ} :
    IsJleliSametTheta θ ↔
      (∀ t > 0, 1 < θ t) ∧ MonotoneOn θ (Ioi 0) ∧
        (∀ u : ℕ → ℝ, (∀ n, 0 < u n) →
          (Tendsto (fun n ↦ θ (u n)) atTop (nhds 1) ↔ Tendsto u atTop (nhds 0))) ∧
        (∃ r ∈ Ioo (0 : ℝ) 1,
          (∃ l > 0, Tendsto (fun t : ℝ ↦ (θ t - 1) / t ^ r) (nhdsWithin 0 (Ioi 0)) (nhds l)) ∨
            Tendsto (fun t : ℝ ↦ (θ t - 1) / t ^ r) (nhdsWithin 0 (Ioi 0)) atTop) :=
  isJleliSametTheta_iff

/-- Górnicki (2017) right-inverse lemma: every surjective self-mapping $U : M \to M$ admits a
right inverse $U^* : M \to M$ satisfying $U \circ U^* = \mathrm{id}$. -/
theorem gornicki_rightInverse_lemma {M : Type*} {U : M → M} (hsurj : Function.Surjective U) :
    ∃ Ustar : M → M, U ∘ Ustar = id := by
  obtain ⟨Ustar, hinv⟩ := Function.surjective_iff_hasRightInverse.mp hsurj
  exact ⟨Ustar, funext hinv⟩

/-- Characterization of a regular ordered space: every monotone convergent sequence is bounded
above termwise by its limit. -/
theorem regularOrderedSpace_iff (M : Type*) [TopologicalSpace M] [Preorder M] :
    IsRegularOrderedSpace M ↔
      ∀ {x : ℕ → M} {a : M}, Monotone x → Tendsto x atTop (nhds a) → ∀ n, x n ≤ a :=
  isRegularOrderedSpace_iff M

end ControlClassesAndOrderTools

section YesilkayaAydinAndPopescu

open Filter Set
open scoped Topology

/-- Yeşilkaya and Aydın (2020) ordered $\theta$-expansive fixed-point theorem: on a complete
partially ordered metric space, if $U$ is ordered $\theta$-expansive, $U^*$ is a monotone right
inverse of $U$ with $x_0 \le U^* x_0$, and either $U$ is continuous or $M$ is regular ordered,
then $U$ admits a fixed point. -/
theorem yesilkaya_theorem_1_3 {M : Type*} [MetricSpace M] [CompleteSpace M] [PartialOrder M]
    {U : M → M} (hU : IsOrderedThetaExpansive U) (Ustar : M → M) (hinv : ∀ x, U (Ustar x) = x)
    (hmono : Monotone Ustar) (x₀ : M) (hx₀ : x₀ ≤ Ustar x₀)
    (hreg : Continuous U ∨ IsRegularOrderedSpace M) :
    ∃ p : M, Function.IsFixedPt U p :=
  hU.exists_fixedPt Ustar hinv hmono x₀ hx₀ hreg

/-- Yeşilkaya and Aydın (2020) min-type $\theta$-expansive fixed-point theorem: on a nonempty
complete metric space, a continuous surjective self-mapping $U$ satisfying the min-type
$(\theta, \eta)$-expansive inequality for $\theta \in \Theta$ and $\eta > 1$ admits a fixed
point. -/
theorem yesilkaya_theorem_1_4 {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    {U : M → M} {θ : ℝ → ℝ} {η : ℝ} (hcont : Continuous U) (hsurj : Function.Surjective U)
    (hθ : IsJleliSametTheta θ) (hη : 1 < η)
    (hmin : ∀ x z : M, U x ≠ x → U z ≠ z → U x ≠ U z →
      0 < min (dist x z) (min (dist x (U x)) (dist z (U z))) →
      (θ (min (dist x z) (min (dist x (U x)) (dist z (U z))))) ^ η ≤ θ (dist (U x) (U z))) :
    ∃ p : M, Function.IsFixedPt U p := by
  obtain ⟨r, hr, c, hc, δ, hδ, hbd⟩ := hθ.exists_lower_poly_bound
  exact exists_fixedPt_of_min_phi_expansive_growth hθ.1 hθ.monotoneOn hη
    ⟨r, hr.1, c, hc, δ, hδ, hbd⟩ hcont hsurj hmin

/-- Yeşilkaya and Aydın (2020) common fixed-point theorem for weakly compatible pairs: on a
nonempty metric space, if $U, V$ are weakly compatible with $V(M) \subseteq U(M)$, satisfy the
relative $(\theta, \eta)$-expansive inequality for $\theta \in \Theta$ and $\eta > 1$, and one
of $U(M)$ or $V(M)$ is complete, then $U$ and $V$ have a unique common fixed point. -/
theorem yesilkaya_theorem_1_5 {M : Type*} [MetricSpace M] [Nonempty M]
    {U V : M → M} {θ : ℝ → ℝ} {η : ℝ} (hcompat : Function.WeaklyCompatible U V)
    (hrange : range V ⊆ range U) (hθ : IsJleliSametTheta θ) (hη : 1 < η)
    (hexp : ∀ x z : M, V x ≠ V z →
      0 < dist (U x) (U z) ∧ (θ (dist (V x) (V z))) ^ η ≤ θ (dist (U x) (U z)))
    (hcomp : IsComplete (range U) ∨ IsComplete (range V)) :
    ∃! p : M, U p = p ∧ V p = p :=
  IsPhiExpansiveWrtWith.existsUnique_commonFixedPt
    ⟨hθ.1, hθ.monotoneOn, hη, fun x z hpos ↦ hexp x z (dist_pos.mp hpos)⟩
    hcompat hrange hcomp

/-- Popescu (2021) subsequence extraction lemma on a pseudometric space: if a non-Cauchy
sequence $(x_n)$ satisfies $d(x_n, x_{n+1}) \to 0$, then there exist $\varepsilon > 0$ and
strictly increasing index sequences $(m_k), (n_k)$ with $k \le m_k < n_k$ such that both
$d(x_{m_k}, x_{n_k})$ and $d(x_{m_k+1}, x_{n_k+1})$ remain strictly above $\varepsilon$ and
converge to $\varepsilon$. -/
theorem popescu_lemma {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} (hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (nhds 0))
    (hcauchy : ¬ CauchySeq x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ,
      StrictMono m ∧ StrictMono n ∧
      (∀ k, k ≤ m k ∧ m k < n k) ∧
      (∀ k, ε < dist (x (m k)) (x (n k))) ∧
      (∀ k, ε < dist (x (m k + 1)) (x (n k + 1))) ∧
      Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (nhds ε) ∧
      Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k + 1))) atTop (nhds ε) := by
  obtain ⟨ε, hε, m₀, n₀, hmn₀, hgt1₀, hgt2₀, ht1₀, ht2₀⟩ :=
    exists_subseq_gt_dist_tendsto_of_not_cauchySeq hstep hcauchy
  let idx : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ n₀ prev + 1
  have hidx_succ : ∀ k, idx (k + 1) = n₀ (idx k) + 1 := fun _ ↦ rfl
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ by
    have hk := hmn₀ (idx k)
    rw [hidx_succ]
    omega
  refine ⟨ε, hε, m₀ ∘ idx, n₀ ∘ idx, ?_, ?_, ?_,
    fun k ↦ hgt1₀ (idx k), fun k ↦ hgt2₀ (idx k),
    ht1₀.comp hidx_mono.tendsto_atTop, ht2₀.comp hidx_mono.tendsto_atTop⟩
  · refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have h1 := hmn₀ (idx k)
    have h2 := hmn₀ (idx (k + 1))
    rw [hidx_succ] at h2
    simp only [Function.comp_apply, hidx_succ]
    omega
  · refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have h2 := hmn₀ (idx (k + 1))
    rw [hidx_succ] at h2
    simp only [Function.comp_apply, hidx_succ]
    omega
  · intro k
    have hk := hmn₀ (idx k)
    have hle : k ≤ idx k := hidx_mono.id_le k
    change k ≤ m₀ (idx k) ∧ m₀ (idx k) < n₀ (idx k)
    omega

end YesilkayaAydinAndPopescu

end Papers.arxiv_2307_04524
