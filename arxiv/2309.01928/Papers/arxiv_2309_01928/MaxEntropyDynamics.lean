module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v3),
   https://arxiv.org/abs/2309.01928v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2309_01928.CoinModels
public import Papers.arxiv_2309_01928.FiberBundle
import Mathlib.Tactic.Linarith

/-!
# Maximum-Entropy Section, Lifted Flow $K_t$, and Moving Disk Dynamics (`arXiv:2309.01928v3`)

This module formalizes the second half of Section 3.2 and Section 4 (*Dynamics*) of László E.
Szabó, Márton Gömöri, and Zalán Gyenis, *Questionable and Unquestionable in Quantum Mechanics*
(`arXiv:2309.01928v3`):

1. **Shannon entropy & continuous maximum-entropy section $\sigma$ (Section 3.2)**:
   `shannonEntropy`, `continuous_shannonEntropy`, `strictConcaveOn_shannonEntropy`,
   `existsUnique_maxEntropyPt`, `maxEntropySection`, `continuousOn_maxEntropySection`,
   `liftedStateManifold` ($\Lambda_\sigma = \sigma(D(\Lambda))$), and the operational bridge
   `image_probSimplex_vertexProj_binaryVertexOfChoice` showing
   $D(\Lambda) = \nu^*(M, S)$ (and $= \varphi(M, S)$ when $\mathfrak{P} = \emptyset$).
2. **Lifted one-parameter group $K_t = \sigma \circ F_t \circ D$ (Section 4)**:
   `liftedSimplexFlow` and `liftedOneParamGroup` on $\Lambda_\sigma$.
3. **Threaded-rod Moving Disk dynamics & non-convexity (Section 4, Figure 2 `\label{fig:csavar}`)**:
   `movingDiskHeadFlow`, `movingDiskTailFlow`, `movingDiskOneParamGroup` on $[1/5, 4/5]$,
   `movingDiskStateFlow`, `movingDiskCoinOneParamGroup` on `continuousCoinStates`,
   `movingDiskHeadFlow_not_preserve_convexCombo`, `movingDiskStateFlow_not_preserve_convexCombo`,
   and `oscillatingCoin_not_oneParamGroup` illustrating how condition **(E4)** can fail for an
   oscillating threaded rod.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

section MaxEntropySection

variable {Θ ι : Type*} [Fintype Θ]

/-- The Shannon entropy
$H(\vec{\lambda}) = -\sum_{\vartheta \in \Theta} \lambda_\vartheta \log \lambda_\vartheta$
of a weight vector $\vec{\lambda} \in \mathbb{R}^{|\Theta|}$ (Section 3.2). -/
noncomputable def shannonEntropy (lam : Θ → ℝ) : ℝ :=
  ∑ ϑ : Θ, Real.negMulLog (lam ϑ)

lemma shannonEntropy_def (lam : Θ → ℝ) :
    shannonEntropy lam = ∑ ϑ : Θ, Real.negMulLog (lam ϑ) := rfl

variable (Θ)

/-- The Shannon entropy $H : \mathbb{R}^{|\Theta|} \to \mathbb{R}$ is continuous. -/
theorem continuous_shannonEntropy :
    Continuous (@shannonEntropy Θ _) := by
  unfold shannonEntropy
  have _ := Real.continuous_negMulLog
  fun_prop

/-- The Shannon entropy $H$ is strictly concave on the nonnegative orthant
$[0, \infty)^\Theta \subseteq \mathbb{R}^{|\Theta|}$. -/
theorem strictConcaveOn_shannonEntropy :
    StrictConcaveOn ℝ (Set.Ici (0 : Θ → ℝ)) (@shannonEntropy Θ _) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h_exists : ∃ ϑ : Θ, x ϑ ≠ y ϑ := by
    by_contra h_all; push Not at h_all; exact hxy (funext h_all)
  obtain ⟨ϑ₀, hϑ₀⟩ := h_exists
  simp only [shannonEntropy, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Pi.add_apply, Pi.smul_apply]
  classical
  refine Finset.sum_lt_sum (fun ϑ _ ↦ ?_) ⟨ϑ₀, Finset.mem_univ ϑ₀, ?_⟩
  · exact Real.concaveOn_negMulLog.2 (hx ϑ) (hy ϑ) (le_of_lt ha) (le_of_lt hb) hab
  · exact Real.strictConcaveOn_negMulLog.2 (hx ϑ₀) (hy ϑ₀) hϑ₀ ha hb hab

variable {Θ}

/-- Every nonempty compact convex subset $S \subseteq \Lambda$ of the standard probability
simplex has a unique point $\vec{c}(S) \in S$ maximizing the Shannon entropy $H$ on $S$. -/
theorem existsUnique_maxEntropyPt {S : Set (Θ → ℝ)}
    (hS_sub : S ⊆ probSimplex Θ) (hS_ne : S.Nonempty)
    (hS_compact : IsCompact S) (hS_convex : Convex ℝ S) :
    ∃! c : Θ → ℝ, c ∈ S ∧ ∀ lam ∈ S, shannonEntropy lam ≤ shannonEntropy c := by
  obtain ⟨c, hc_mem, hc_max⟩ :=
    hS_compact.exists_isMaxOn hS_ne (continuous_shannonEntropy Θ).continuousOn
  refine ⟨c, ⟨hc_mem, fun lam hlam ↦ hc_max hlam⟩, fun c' ⟨hc'_mem, hc'_max⟩ ↦ ?_⟩
  by_contra hne
  have hc_mem' := mem_probSimplex_iff.1 (hS_sub hc_mem)
  have hc'_mem' := mem_probSimplex_iff.1 (hS_sub hc'_mem)
  have hc_nonneg : c ∈ Set.Ici (0 : Θ → ℝ) := fun ϑ ↦ hc_mem'.1 ϑ
  have hc'_nonneg : c' ∈ Set.Ici (0 : Θ → ℝ) := fun ϑ ↦ hc'_mem'.1 ϑ
  have h_half_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h_half_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hm_mem : (1 / 2 : ℝ) • c' + (1 / 2 : ℝ) • c ∈ S :=
    hS_convex hc'_mem hc_mem (le_of_lt h_half_pos) (le_of_lt h_half_pos) h_half_sum
  have h_strict := (strictConcaveOn_shannonEntropy Θ).2 hc'_nonneg hc_nonneg hne
    h_half_pos h_half_pos h_half_sum
  have h_le1 : shannonEntropy ((1 / 2 : ℝ) • c' + (1 / 2 : ℝ) • c) ≤ shannonEntropy c :=
    hc_max hm_mem
  have h_le2 : shannonEntropy c ≤ shannonEntropy c' := hc'_max c hc_mem
  simp only [smul_eq_mul] at h_strict
  linarith

/-- The maximum-entropy section $\sigma : D(\Lambda) \to \Lambda$ sending each
$\vec{Z} \in D(\Lambda)$ to the unique maximizer $\vec{c}(D^{-1}(\vec{Z}))$ of the Shannon
entropy $H$ on the fiber $D^{-1}(\vec{Z})$ (and to $0$ outside $D(\Lambda)$, equation (49)
`\label{eq:section}`). -/
noncomputable def maxEntropySection (w : Θ → (ι → ℝ)) (Z : ι → ℝ) : Θ → ℝ := by
  classical
  exact if hZ : Z ∈ vertexProj w '' probSimplex Θ then
    Classical.choose (existsUnique_maxEntropyPt (vertexFiber_subset_probSimplex w Z)
      ((vertexFiber_nonempty_iff_mem_image w Z).2 hZ)
      (isCompact_vertexFiber w Z) (convex_vertexFiber w Z)).exists
  else 0

/-- For every $\vec{Z} \in D(\Lambda)$, $\sigma(\vec{Z})$ lies in the fiber $D^{-1}(\vec{Z})$
and maximizes the Shannon entropy $H$ on $D^{-1}(\vec{Z})$. -/
theorem maxEntropySection_spec (w : Θ → (ι → ℝ)) {Z : ι → ℝ}
    (hZ : Z ∈ vertexProj w '' probSimplex Θ) :
    maxEntropySection w Z ∈ vertexFiber w Z ∧
      ∀ lam ∈ vertexFiber w Z, shannonEntropy lam ≤ shannonEntropy (maxEntropySection w Z) := by
  classical
  simp only [maxEntropySection, hZ, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_maxEntropyPt (vertexFiber_subset_probSimplex w Z)
    ((vertexFiber_nonempty_iff_mem_image w Z).2 hZ)
    (isCompact_vertexFiber w Z) (convex_vertexFiber w Z)).exists

/-- For every $\vec{Z} \in D(\Lambda)$, $\sigma(\vec{Z}) \in D^{-1}(\vec{Z})$. -/
theorem maxEntropySection_mem_vertexFiber (w : Θ → (ι → ℝ)) {Z : ι → ℝ}
    (hZ : Z ∈ vertexProj w '' probSimplex Θ) :
    maxEntropySection w Z ∈ vertexFiber w Z :=
  (maxEntropySection_spec w hZ).1

/-- For every $\vec{Z} \in D(\Lambda)$, $\sigma(\vec{Z}) \in \Lambda$. -/
theorem maxEntropySection_mem_probSimplex (w : Θ → (ι → ℝ)) {Z : ι → ℝ}
    (hZ : Z ∈ vertexProj w '' probSimplex Θ) :
    maxEntropySection w Z ∈ probSimplex Θ :=
  (maxEntropySection_mem_vertexFiber w hZ).1

/-- The section identity $D(\sigma(\vec{Z})) = \vec{Z}$ for all $\vec{Z} \in D(\Lambda)$. -/
theorem vertexProj_maxEntropySection (w : Θ → (ι → ℝ)) {Z : ι → ℝ}
    (hZ : Z ∈ vertexProj w '' probSimplex Θ) :
    vertexProj w (maxEntropySection w Z) = Z :=
  (maxEntropySection_mem_vertexFiber w hZ).2

/-- For every $\vec{Z} \in D(\Lambda)$ and $\vec{\lambda} \in D^{-1}(\vec{Z})$,
$H(\vec{\lambda}) \le H(\sigma(\vec{Z}))$. -/
theorem le_shannonEntropy_maxEntropySection (w : Θ → (ι → ℝ)) {Z : ι → ℝ}
    (hZ : Z ∈ vertexProj w '' probSimplex Θ) {lam : Θ → ℝ} (hlam : lam ∈ vertexFiber w Z) :
    shannonEntropy lam ≤ shannonEntropy (maxEntropySection w Z) :=
  (maxEntropySection_spec w hZ).2 lam hlam

/-- Characterization of $\sigma(\vec{Z})$ as the unique entropy maximizer on $D^{-1}(\vec{Z})$. -/
theorem maxEntropySection_eq_of_isMax (w : Θ → (ι → ℝ)) {Z : ι → ℝ}
    (hZ : Z ∈ vertexProj w '' probSimplex Θ) {c : Θ → ℝ} (hc : c ∈ vertexFiber w Z)
    (hmax : ∀ lam ∈ vertexFiber w Z, shannonEntropy lam ≤ shannonEntropy c) :
    maxEntropySection w Z = c := by
  have h_uniq := existsUnique_maxEntropyPt (vertexFiber_subset_probSimplex w Z)
    ((vertexFiber_nonempty_iff_mem_image w Z).2 hZ)
    (isCompact_vertexFiber w Z) (convex_vertexFiber w Z)
  exact h_uniq.unique (maxEntropySection_spec w hZ) ⟨hc, hmax⟩

/-- Strictly smaller Shannon entropy at any point $\vec{\mu} \in D^{-1}(\vec{Z})$ distinct from
$\sigma(\vec{Z})$. -/
theorem shannonEntropy_lt_maxEntropySection_of_ne (w : Θ → (ι → ℝ)) {Z : ι → ℝ}
    (hZ : Z ∈ vertexProj w '' probSimplex Θ) {μ : Θ → ℝ} (hμ : μ ∈ vertexFiber w Z)
    (hne : μ ≠ maxEntropySection w Z) :
    shannonEntropy μ < shannonEntropy (maxEntropySection w Z) := by
  refine lt_of_le_of_ne (le_shannonEntropy_maxEntropySection w hZ hμ) (fun h_eq ↦ hne ?_)
  exact (maxEntropySection_eq_of_isMax w hZ hμ (fun lam hlam ↦ by
    rw [h_eq]; exact le_shannonEntropy_maxEntropySection w hZ hlam)).symm

private lemma exists_pos_le_dist_vertexProj [Fintype ι] (w : Θ → (ι → ℝ))
    (Z : ι → ℝ) {C : Set (Θ → ℝ)} (hC_compact : IsCompact C)
    (hC_ne_Z : ∀ μ ∈ C, vertexProj w μ ≠ Z) :
    ∃ δ > 0, ∀ μ ∈ C, δ ≤ dist (vertexProj w μ) Z := by
  by_cases hC_ne : C.Nonempty
  · obtain ⟨μ₀, hμ₀_C, hμ₀_min⟩ := hC_compact.exists_isMinOn hC_ne
      ((continuous_vertexProj w).dist continuous_const).continuousOn
    exact ⟨dist (vertexProj w μ₀) Z, dist_pos.2 (hC_ne_Z μ₀ hμ₀_C), fun μ hμ ↦ hμ₀_min hμ⟩
  · exact ⟨1, zero_lt_one, fun μ hμ ↦ (hC_ne ⟨μ, hμ⟩).elim⟩

/-- **Lemma (Section 3.2, continuity of $\sigma$)**: The maximum-entropy section
$\sigma : D(\Lambda) \to \Lambda$ is continuous on $D(\Lambda)$. -/
theorem continuousOn_maxEntropySection [Finite ι] (w : Θ → (ι → ℝ)) :
    ContinuousOn (maxEntropySection w) (vertexProj w '' probSimplex Θ) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  intro Z hZ
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let M : Set (Θ → ℝ) := maxEntropySection w '' (vertexProj w '' probSimplex Θ)
  let K : Set (Θ → ℝ) := probSimplex Θ ∩ { μ | ε ≤ dist μ (maxEntropySection w Z) }
  let C : Set (Θ → ℝ) := closure M ∩ K
  have hK_closed : IsClosed K :=
    (isClosed_probSimplex Θ).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK_compact : IsCompact K :=
    (isCompact_probSimplex Θ).of_isClosed_subset hK_closed Set.inter_subset_left
  have hC_compact : IsCompact C := hK_compact.inter_left isClosed_closure
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_dist_vertexProj w Z hC_compact
    (fun μ₀ hμ₀ h_eq ↦ by
      have hμ₀_ne : μ₀ ≠ maxEntropySection w Z := fun h_same ↦ by
        have h_ge : ε ≤ dist μ₀ (maxEntropySection w Z) := hμ₀.2.2
        rw [h_same, dist_self] at h_ge
        linarith
      have h_lt := shannonEntropy_lt_maxEntropySection_of_ne w hZ ⟨hμ₀.2.1, h_eq⟩ hμ₀_ne
      let η : ℝ := (shannonEntropy (maxEntropySection w Z) - shannonEntropy μ₀) / 3
      have hη_pos : 0 < η := by dsimp [η]; linarith
      obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
        Metric.continuousAt_iff.1 (continuous_shannonEntropy Θ).continuousAt η hη_pos
      obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
        Metric.continuousAt_iff.1 (continuous_shannonEntropy Θ).continuousAt η hη_pos
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := lowerHemicontinuous_vertexFiber w Z hr₂_pos
      obtain ⟨r₃, hr₃_pos, hr₃⟩ :=
        Metric.continuousAt_iff.1 (continuous_vertexProj w).continuousAt δ₁ hδ₁_pos
      obtain ⟨μ, hμ_M, hμ_dist⟩ :=
        Metric.mem_closure_iff.1 hμ₀.1 (min r₁ r₃) (lt_min hr₁_pos hr₃_pos)
      rw [dist_comm] at hμ_dist
      obtain ⟨Z', hZ'_mem, rfl⟩ := hμ_M
      have h_ent_μ : dist (shannonEntropy (maxEntropySection w Z')) (shannonEntropy μ₀) < η :=
        hr₁ (lt_of_lt_of_le hμ_dist (min_le_left _ _))
      have h_proj_dist : dist Z' Z < δ₁ := by
        rw [← vertexProj_maxEntropySection w hZ'_mem, ← h_eq]
        exact hr₃ (lt_of_lt_of_le hμ_dist (min_le_right _ _))
      have h_inf_lt : Metric.infDist (maxEntropySection w Z) (vertexFiber w Z') < r₂ :=
        hδ₁ Z' hZ'_mem h_proj_dist (maxEntropySection w Z)
          (maxEntropySection_mem_vertexFiber w hZ)
      obtain ⟨ν, hν_mem, hν_dist⟩ :=
        (Metric.infDist_lt_iff ((vertexFiber_nonempty_iff_mem_image w Z').2 hZ'_mem)).1 h_inf_lt
      rw [dist_comm] at hν_dist
      have h_ent_ν : dist (shannonEntropy ν) (shannonEntropy (maxEntropySection w Z)) < η :=
        hr₂ hν_dist
      have h_ν_le : shannonEntropy ν ≤ shannonEntropy (maxEntropySection w Z') :=
        le_shannonEntropy_maxEntropySection w hZ'_mem hν_mem
      rw [Real.dist_eq] at h_ent_μ h_ent_ν
      have h_abs1 := (abs_lt.1 h_ent_μ).2
      have h_abs2 := (abs_lt.1 h_ent_ν).1
      dsimp [η] at h_abs1 h_abs2
      linarith)
  refine ⟨δ, hδ_pos, fun Z' hZ' hdist ↦ ?_⟩
  by_contra h_not_lt
  push Not at h_not_lt
  have h_le : δ ≤ dist (vertexProj w (maxEntropySection w Z')) Z :=
    hδ (maxEntropySection w Z')
      ⟨subset_closure ⟨Z', hZ', rfl⟩, maxEntropySection_mem_probSimplex w hZ', h_not_lt⟩
  rw [vertexProj_maxEntropySection w hZ'] at h_le
  linarith

/-- The lifted state space $\Lambda_\sigma = \sigma(D(\Lambda)) \subseteq \Lambda$ obtained as
the image of $D(\Lambda)$ under the maximum-entropy section $\sigma$ (equation (51)
`\label{eq:Lambda0}`). -/
noncomputable def liftedStateManifold (w : Θ → (ι → ℝ)) : Set (Θ → ℝ) :=
  maxEntropySection w '' (vertexProj w '' probSimplex Θ)

lemma liftedStateManifold_def (w : Θ → (ι → ℝ)) :
    liftedStateManifold w = maxEntropySection w '' (vertexProj w '' probSimplex Θ) := rfl

/-- Every point of $\Lambda_\sigma$ belongs to the standard probability simplex $\Lambda$. -/
theorem liftedStateManifold_subset_probSimplex (w : Θ → (ι → ℝ)) :
    liftedStateManifold w ⊆ probSimplex Θ := by
  rintro _ ⟨Z, hZ, rfl⟩
  exact maxEntropySection_mem_probSimplex w hZ

/-- On $\Lambda_\sigma = \sigma(D(\Lambda))$, the composition $\sigma \circ D$ is the
identity. -/
theorem maxEntropySection_vertexProj_of_mem_liftedStateManifold (w : Θ → (ι → ℝ))
    {lam : Θ → ℝ} (hlam : lam ∈ liftedStateManifold w) :
    maxEntropySection w (vertexProj w lam) = lam := by
  rcases hlam with ⟨Z, hZ, rfl⟩
  rw [vertexProj_maxEntropySection w hZ]

/-- For every $\vec{\lambda} \in \Lambda_\sigma$, $D(\vec{\lambda}) \in D(\Lambda)$. -/
theorem vertexProj_mem_image_of_mem_liftedStateManifold (w : Θ → (ι → ℝ))
    {lam : Θ → ℝ} (hlam : lam ∈ liftedStateManifold w) :
    vertexProj w lam ∈ vertexProj w '' probSimplex Θ :=
  ⟨lam, liftedStateManifold_subset_probSimplex w hlam, rfl⟩

end MaxEntropySection

section OperationalBridge

/-- For any operational setup $S$, the image of `probSimplex S.ChoiceIdx` under the vertex bundle
projection `vertexProj S.binaryVertexOfChoice` is `S.vertexHullPolytope` ($\nu^*(M, S)$). -/
theorem image_probSimplex_vertexProj_binaryVertexOfChoice (S : OperationalSetup) :
    vertexProj S.binaryVertexOfChoice '' probSimplex S.ChoiceIdx = S.vertexHullPolytope := by
  rw [image_probSimplex_vertexProj, ← S.binaryVertices_eq_range_binaryVertexOfChoice,
    OperationalSetup.vertexHullPolytope_def]

/-- When $\mathfrak{P} = \emptyset$, the bundle projection image
`vertexProj S.binaryVertexOfChoice '' probSimplex S.ChoiceIdx` coincides with the full state
polytope $\varphi(M, S)$. -/
theorem image_probSimplex_vertexProj_binaryVertexOfChoice_eq_phiPolytope
    (S : OperationalSetup) (hP : S.possibleMeas = ∅) :
    vertexProj S.binaryVertexOfChoice '' probSimplex S.ChoiceIdx = S.phiPolytope := by
  rw [image_probSimplex_vertexProj_binaryVertexOfChoice,
    S.phiPolytope_eq_vertexHullPolytope_of_possibleMeas_empty hP]

end OperationalBridge

section LiftedDynamics

variable {Θ ι : Type*} [Fintype Θ]

/-- The lifted flow $K_t(\vec{\lambda}) = \sigma(F_t(D(\vec{\lambda})))$ on $\Lambda_\sigma$
induced by a one-parameter group $F_t$ on $D(\Lambda)$ (Section 4). -/
noncomputable def liftedSimplexFlow (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ)) (t : ℝ) (lam : Θ → ℝ) : Θ → ℝ :=
  maxEntropySection w (F.flow t (vertexProj w lam))

lemma liftedSimplexFlow_def (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ)) (t : ℝ) (lam : Θ → ℝ) :
    liftedSimplexFlow w F t lam = maxEntropySection w (F.flow t (vertexProj w lam)) := rfl

/-- The lifted flow $K_t$ maps $\Lambda_\sigma = \sigma(D(\Lambda))$ into itself. -/
theorem liftedSimplexFlow_mapsTo (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ)) (t : ℝ) :
    Set.MapsTo (liftedSimplexFlow w F t)
      (liftedStateManifold w) (liftedStateManifold w) :=
  fun lam hlam ↦ ⟨F.flow t (vertexProj w lam),
    F.flow_mem t (vertexProj_mem_image_of_mem_liftedStateManifold w hlam), rfl⟩

/-- At $t = 0$, the lifted flow $K_0$ is the identity on $\Lambda_\sigma$. -/
theorem liftedSimplexFlow_zero (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ))
    {lam : Θ → ℝ} (hlam : lam ∈ liftedStateManifold w) :
    liftedSimplexFlow w F 0 lam = lam := by
  unfold liftedSimplexFlow
  rw [F.flow_zero (vertexProj w lam) (vertexProj_mem_image_of_mem_liftedStateManifold w hlam),
    maxEntropySection_vertexProj_of_mem_liftedStateManifold w hlam]

/-- The lifted flow satisfies the one-parameter group law $K_{t + s} = K_s \circ K_t$ on
$\Lambda_\sigma$. -/
theorem liftedSimplexFlow_add (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ)) (s t : ℝ)
    {lam : Θ → ℝ} (hlam : lam ∈ liftedStateManifold w) :
    liftedSimplexFlow w F (t + s) lam =
      liftedSimplexFlow w F s (liftedSimplexFlow w F t lam) := by
  have hZ : vertexProj w lam ∈ vertexProj w '' probSimplex Θ :=
    vertexProj_mem_image_of_mem_liftedStateManifold w hlam
  unfold liftedSimplexFlow
  rw [F.flow_add s t (vertexProj w lam) hZ, vertexProj_maxEntropySection w (F.flow_mem t hZ)]

/-- The lifted flow satisfies $K_{-t}(K_t(\vec{\lambda})) = \vec{\lambda}$ on $\Lambda_\sigma$. -/
theorem liftedSimplexFlow_neg_apply (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ)) (t : ℝ)
    {lam : Θ → ℝ} (hlam : lam ∈ liftedStateManifold w) :
    liftedSimplexFlow w F (-t) (liftedSimplexFlow w F t lam) = lam := by
  rw [← liftedSimplexFlow_add w F (-t) t hlam, add_neg_cancel, liftedSimplexFlow_zero w F hlam]

/-- The lifted flow satisfies $K_t(K_{-t}(\vec{\lambda})) = \vec{\lambda}$ on $\Lambda_\sigma$. -/
theorem liftedSimplexFlow_apply_neg (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ)) (t : ℝ)
    {lam : Θ → ℝ} (hlam : lam ∈ liftedStateManifold w) :
    liftedSimplexFlow w F t (liftedSimplexFlow w F (-t) lam) = lam := by
  rw [← liftedSimplexFlow_add w F t (-t) hlam, neg_add_cancel, liftedSimplexFlow_zero w F hlam]

/-- **Section 4**: The lifted transformation family $K_t = \sigma \circ F_t \circ D$ forms a
one-parameter group of continuous transformations on $\Lambda_\sigma = \sigma(D(\Lambda))$. -/
noncomputable def liftedOneParamGroup [Finite ι] (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ)) :
    OneParamGroup (liftedStateManifold w) where
  flow := liftedSimplexFlow w F
  mapsTo := liftedSimplexFlow_mapsTo w F
  injOn t lam₁ h₁ lam₂ h₂ h_eq := by
    have h := congrArg (liftedSimplexFlow w F (-t)) h_eq
    rwa [liftedSimplexFlow_neg_apply w F t h₁, liftedSimplexFlow_neg_apply w F t h₂] at h
  surjOn t lam hlam :=
    ⟨liftedSimplexFlow w F (-t) lam, liftedSimplexFlow_mapsTo w F (-t) hlam,
      liftedSimplexFlow_apply_neg w F t hlam⟩
  continuousOn := by
    have h_proj_cont : Continuous (fun p : ℝ × (Θ → ℝ) ↦ (p.1, vertexProj w p.2)) :=
      continuous_fst.prodMk ((continuous_vertexProj w).comp continuous_snd)
    have h_proj_maps : Set.MapsTo (fun p : ℝ × (Θ → ℝ) ↦ (p.1, vertexProj w p.2))
        (Set.univ ×ˢ liftedStateManifold w)
        (Set.univ ×ˢ (vertexProj w '' probSimplex Θ)) :=
      fun ⟨_, _⟩ ⟨_, hlam⟩ ↦ ⟨trivial, vertexProj_mem_image_of_mem_liftedStateManifold w hlam⟩
    have h_flow_maps : Set.MapsTo (fun q : ℝ × (ι → ℝ) ↦ F.flow q.1 q.2)
        (Set.univ ×ˢ (vertexProj w '' probSimplex Θ))
        (vertexProj w '' probSimplex Θ) :=
      fun ⟨t, _⟩ ⟨_, hZ⟩ ↦ F.flow_mem t hZ
    exact (continuousOn_maxEntropySection w).comp
      (F.continuousOn.comp h_proj_cont.continuousOn h_proj_maps)
      (h_flow_maps.comp h_proj_maps)
  flow_zero _ hlam := liftedSimplexFlow_zero w F hlam
  flow_add s t _ hlam := liftedSimplexFlow_add w F s t hlam

end LiftedDynamics

section MovingDisk

/-- The Heads-probability time-evolution function
$F_t(z_H) = \frac{4}{5} - \frac{3}{5}
\frac{(4/5 - z_H)/(3/5)}{(4/5 - z_H)/(3/5) + (1 - (4/5 - z_H)/(3/5)) e^{-t}}$
for the threaded-rod Moving Disk biased coin on $[1/5, 4/5]$ (Section 4, equation (53)
`\label{eq:F_t-formula1}`). -/
noncomputable def movingDiskHeadFlow (t zH : ℝ) : ℝ :=
  (4 / 5 : ℝ) - (3 / 5 : ℝ) *
    (((4 / 5 - zH) / (3 / 5)) /
      (((4 / 5 - zH) / (3 / 5)) + (1 - (4 / 5 - zH) / (3 / 5)) * Real.exp (-t)))

lemma movingDiskHeadFlow_def (t zH : ℝ) :
    movingDiskHeadFlow t zH =
      (4 / 5 : ℝ) - (3 / 5 : ℝ) *
        (((4 / 5 - zH) / (3 / 5)) /
          (((4 / 5 - zH) / (3 / 5)) + (1 - (4 / 5 - zH) / (3 / 5)) * Real.exp (-t))) := rfl

/-- The Tails-probability time-evolution function $F_t(z_T) = 1 - F_t(z_H)$ for the
threaded-rod Moving Disk biased coin (Section 4, equation (54) `\label{eq:F_t-formula2}`). -/
noncomputable def movingDiskTailFlow (t zH : ℝ) : ℝ :=
  1 - movingDiskHeadFlow t zH

lemma movingDiskTailFlow_def (t zH : ℝ) :
    movingDiskTailFlow t zH = 1 - movingDiskHeadFlow t zH := rfl

private lemma movingDisk_denom_pos (t : ℝ) {zH : ℝ}
    (hzH : zH ∈ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) :
    0 < ((4 / 5 - zH) / (3 / 5)) + (1 - (4 / 5 - zH) / (3 / 5)) * Real.exp (-t) := by
  have hu_lo : 0 ≤ (4 / 5 - zH) / (3 / 5) := by linarith [hzH.2]
  have hu_hi : (4 / 5 - zH) / (3 / 5) ≤ 1 := by linarith [hzH.1]
  have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
  by_cases hu : (4 / 5 - zH) / (3 / 5) = 0
  · rw [hu]; linarith
  · have hu_pos : 0 < (4 / 5 - zH) / (3 / 5) := lt_of_le_of_ne hu_lo (Ne.symm hu)
    have h_nonneg : 0 ≤ (1 - (4 / 5 - zH) / (3 / 5)) * Real.exp (-t) :=
      mul_nonneg (by linarith) (le_of_lt hexp)
    linarith

/-- At $t = 0$, the Moving Disk Heads-probability flow is the identity: $F_0(z_H) = z_H$. -/
theorem movingDiskHeadFlow_zero (zH : ℝ) :
    movingDiskHeadFlow 0 zH = zH := by
  unfold movingDiskHeadFlow
  simp only [neg_zero, Real.exp_zero, mul_one]
  ring

/-- The Moving Disk Heads-probability flow maps $[1/5, 4/5]$ into $[1/5, 4/5]$ for every $t$. -/
theorem movingDiskHeadFlow_mapsTo (t : ℝ) :
    Set.MapsTo (movingDiskHeadFlow t)
      (Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) (Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) := by
  intro zH hzH
  have hu_lo : 0 ≤ (4 / 5 - zH) / (3 / 5) := by linarith [hzH.2]
  have hu_hi : (4 / 5 - zH) / (3 / 5) ≤ 1 := by linarith [hzH.1]
  have h_denom : 0 < ((4 / 5 - zH) / (3 / 5)) + (1 - (4 / 5 - zH) / (3 / 5)) * Real.exp (-t) :=
    movingDisk_denom_pos t hzH
  have h_second_nonneg : 0 ≤ (1 - (4 / 5 - zH) / (3 / 5)) * Real.exp (-t) :=
    mul_nonneg (by linarith) (le_of_lt (Real.exp_pos (-t)))
  have h_ratio_nonneg :
      0 ≤ ((4 / 5 - zH) / (3 / 5)) /
        (((4 / 5 - zH) / (3 / 5)) + (1 - (4 / 5 - zH) / (3 / 5)) * Real.exp (-t)) :=
    div_nonneg hu_lo (le_of_lt h_denom)
  have h_ratio_le_one :
      ((4 / 5 - zH) / (3 / 5)) /
        (((4 / 5 - zH) / (3 / 5)) + (1 - (4 / 5 - zH) / (3 / 5)) * Real.exp (-t)) ≤ 1 :=
    (div_le_one h_denom).2 (by linarith)
  unfold movingDiskHeadFlow
  constructor <;> linarith

private lemma div_div_add_one_sub_mul {u et es : ℝ} (hdt : u + (1 - u) * et ≠ 0) :
    (u / (u + (1 - u) * et)) /
      (u / (u + (1 - u) * et) + (1 - u / (u + (1 - u) * et)) * es) =
      u / (u + (1 - u) * (et * es)) := by
  have h_denom :
      u / (u + (1 - u) * et) + (1 - u / (u + (1 - u) * et)) * es =
        (u + (1 - u) * (et * es)) / (u + (1 - u) * et) := by
    field_simp [hdt]; ring
  rw [h_denom, div_div_div_cancel_right₀ hdt]

/-- The Moving Disk Heads-probability flow satisfies $F_{t + s}(z_H) = F_s(F_t(z_H))$ on
$[1/5, 4/5]$. -/
theorem movingDiskHeadFlow_add (s t : ℝ) {zH : ℝ}
    (hzH : zH ∈ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) :
    movingDiskHeadFlow (t + s) zH = movingDiskHeadFlow s (movingDiskHeadFlow t zH) := by
  have h_dt_ne : ((4 / 5 - zH) / (3 / 5)) + (1 - (4 / 5 - zH) / (3 / 5)) * Real.exp (-t) ≠ 0 :=
    ne_of_gt (movingDisk_denom_pos t hzH)
  have h_u : (4 / 5 - movingDiskHeadFlow t zH) / (3 / 5) =
      ((4 / 5 - zH) / (3 / 5)) /
        (((4 / 5 - zH) / (3 / 5)) + (1 - (4 / 5 - zH) / (3 / 5)) * Real.exp (-t)) := by
    unfold movingDiskHeadFlow; ring
  rw [movingDiskHeadFlow_def s (movingDiskHeadFlow t zH), h_u,
    div_div_add_one_sub_mul h_dt_ne, movingDiskHeadFlow_def (t + s) zH, neg_add, Real.exp_add]

/-- The inverse relation $F_{-t}(F_t(z_H)) = z_H$ for the Moving Disk flow on $[1/5, 4/5]$. -/
theorem movingDiskHeadFlow_neg_apply (t : ℝ) {zH : ℝ}
    (hzH : zH ∈ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) :
    movingDiskHeadFlow (-t) (movingDiskHeadFlow t zH) = zH := by
  rw [← movingDiskHeadFlow_add (-t) t hzH, add_neg_cancel, movingDiskHeadFlow_zero]

/-- The inverse relation $F_t(F_{-t}(z_H)) = z_H$ for the Moving Disk flow on $[1/5, 4/5]$. -/
theorem movingDiskHeadFlow_apply_neg (t : ℝ) {zH : ℝ}
    (hzH : zH ∈ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) :
    movingDiskHeadFlow t (movingDiskHeadFlow (-t) zH) = zH := by
  rw [← movingDiskHeadFlow_add t (-t) hzH, neg_add_cancel, movingDiskHeadFlow_zero]

/-- The Moving Disk Heads-probability flow $(t, z_H) \mapsto F_t(z_H)$ is jointly continuous on
$\mathbb{R} \times [1/5, 4/5]$. -/
theorem continuousOn_movingDiskHeadFlow :
    ContinuousOn (fun p : ℝ × ℝ ↦ movingDiskHeadFlow p.1 p.2)
      (Set.univ ×ˢ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) := by
  unfold movingDiskHeadFlow
  refine ContinuousOn.sub continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  rintro ⟨t, zH⟩ ⟨_, hzH⟩
  exact ne_of_gt (movingDisk_denom_pos t hzH)

/-- The Moving Disk Heads-probability flow $F_t$ forms a `OneParamGroup` on $[1/5, 4/5]$
satisfying **(E4)** (Section 4). -/
noncomputable def movingDiskOneParamGroup :
    OneParamGroup (Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) where
  flow := movingDiskHeadFlow
  mapsTo := movingDiskHeadFlow_mapsTo
  injOn t z₁ hz₁ z₂ hz₂ h_eq := by
    have h := congrArg (movingDiskHeadFlow (-t)) h_eq
    rwa [movingDiskHeadFlow_neg_apply t hz₁, movingDiskHeadFlow_neg_apply t hz₂] at h
  surjOn t z hz :=
    ⟨movingDiskHeadFlow (-t) z, movingDiskHeadFlow_mapsTo (-t) hz,
      movingDiskHeadFlow_apply_neg t hz⟩
  continuousOn := continuousOn_movingDiskHeadFlow
  flow_zero z _ := movingDiskHeadFlow_zero z
  flow_add s t _ hz := movingDiskHeadFlow_add s t hz

/-- The Moving Disk state-vector flow
$F_t(z_H, z_T, 0) = (F_t(z_H), 1 - F_t(z_H), 0)$ acting on `biasedCoinSetup.StateVec`
(Section 4, equations (53)–(54)). -/
noncomputable def movingDiskStateFlow (t : ℝ) (Z : biasedCoinSetup.StateVec) :
    biasedCoinSetup.StateVec :=
  coinVec (movingDiskHeadFlow t (Z (Sum.inl coinHeadsIdx)))
    (movingDiskTailFlow t (Z (Sum.inl coinHeadsIdx)))

lemma movingDiskStateFlow_def (t : ℝ) (Z : biasedCoinSetup.StateVec) :
    movingDiskStateFlow t Z =
      coinVec (movingDiskHeadFlow t (Z (Sum.inl coinHeadsIdx)))
        (movingDiskTailFlow t (Z (Sum.inl coinHeadsIdx))) := rfl

@[simp, grind =]
lemma movingDiskStateFlow_coinVec (t zH zT : ℝ) :
    movingDiskStateFlow t (coinVec zH zT) =
      coinVec (movingDiskHeadFlow t zH) (1 - movingDiskHeadFlow t zH) := rfl

private lemma mem_continuousCoinStates_iff {Z : biasedCoinSetup.StateVec} :
    Z ∈ continuousCoinStates ↔
      ∃ zH ∈ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ), Z = coinVec zH (1 - zH) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a * (4 / 5) + b * (1 / 5), ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [coinStateH_def, coinStateT_def, coinVec_smul, coinVec_smul, coinVec_add]
    congr 1; linarith
  · rintro ⟨zH, hzH, rfl⟩
    refine ⟨(zH - 1 / 5) / (3 / 5), (4 / 5 - zH) / (3 / 5),
      by linarith [hzH.1], by linarith [hzH.2], by linarith, ?_⟩
    rw [coinStateH_def, coinStateT_def, coinVec_smul, coinVec_smul, coinVec_add]
    congr 1 <;> linarith

/-- The Moving Disk state-vector flow $F_t$ forms a `OneParamGroup` on the continuous coin state
space $\varPhi = [\vec{Z}_H, \vec{Z}_T]$ (`continuousCoinStates`), satisfying **(E4)**
(Section 4). -/
noncomputable def movingDiskCoinOneParamGroup :
    OneParamGroup continuousCoinStates where
  flow := movingDiskStateFlow
  mapsTo t Z hZ := by
    obtain ⟨zH, hzH, rfl⟩ := mem_continuousCoinStates_iff.1 hZ
    rw [movingDiskStateFlow_coinVec]
    exact mem_continuousCoinStates_iff.2
      ⟨movingDiskHeadFlow t zH, movingDiskHeadFlow_mapsTo t hzH, rfl⟩
  injOn t Z₁ h₁ Z₂ h₂ h_eq := by
    obtain ⟨z₁, hz₁, rfl⟩ := mem_continuousCoinStates_iff.1 h₁
    obtain ⟨z₂, hz₂, rfl⟩ := mem_continuousCoinStates_iff.1 h₂
    simp only [movingDiskStateFlow_coinVec, coinVec_inj] at h_eq
    have hz_eq := movingDiskOneParamGroup.injOn t hz₁ hz₂ h_eq.1
    rw [hz_eq]
  surjOn t Z hZ := by
    obtain ⟨zH, hzH, rfl⟩ := mem_continuousCoinStates_iff.1 hZ
    refine ⟨coinVec (movingDiskHeadFlow (-t) zH) (1 - movingDiskHeadFlow (-t) zH),
      mem_continuousCoinStates_iff.2 ⟨_, movingDiskHeadFlow_mapsTo (-t) hzH, rfl⟩, ?_⟩
    simp only [movingDiskStateFlow_coinVec, movingDiskHeadFlow_apply_neg t hzH]
  continuousOn := by
    have h_head : Continuous (fun p : ℝ × biasedCoinSetup.StateVec ↦
        (p.1, p.2 (Sum.inl coinHeadsIdx))) :=
      continuous_fst.prodMk ((continuous_apply (Sum.inl coinHeadsIdx)).comp continuous_snd)
    have h_maps : Set.MapsTo (fun p : ℝ × biasedCoinSetup.StateVec ↦
        (p.1, p.2 (Sum.inl coinHeadsIdx)))
        (Set.univ ×ˢ continuousCoinStates)
        (Set.univ ×ˢ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) := by
      rintro ⟨t, Z⟩ ⟨_, hZ⟩
      obtain ⟨zH, hzH, rfl⟩ := mem_continuousCoinStates_iff.1 hZ
      exact ⟨trivial, by simpa using hzH⟩
    have h_flow : ContinuousOn (fun p : ℝ × biasedCoinSetup.StateVec ↦
        movingDiskHeadFlow p.1 (p.2 (Sum.inl coinHeadsIdx)))
        (Set.univ ×ˢ continuousCoinStates) :=
      continuousOn_movingDiskHeadFlow.comp h_head.continuousOn h_maps
    refine continuousOn_pi.2 fun idx ↦ ?_
    rcases idx with (⟨r, i⟩ | s)
    · fin_cases r; fin_cases i
      · exact h_flow
      · exact ContinuousOn.sub continuousOn_const h_flow
    · simp only [movingDiskStateFlow_def, coinVec_inr]
      exact continuousOn_const
  flow_zero Z hZ := by
    obtain ⟨zH, _, rfl⟩ := mem_continuousCoinStates_iff.1 hZ
    simp [movingDiskStateFlow_coinVec, movingDiskHeadFlow_zero]
  flow_add s t Z hZ := by
    obtain ⟨zH, hzH, rfl⟩ := mem_continuousCoinStates_iff.1 hZ
    simp [movingDiskStateFlow_coinVec, movingDiskHeadFlow_add s t hzH]

/-- The Moving Disk Heads-probability flow $F_t$ does not preserve convex combinations: at $t = 2$,
$F_2(\frac{1}{2} \cdot \frac{7}{10} + \frac{1}{2} \cdot \frac{3}{10}) \ne
\frac{1}{2} F_2(\frac{7}{10}) + \frac{1}{2} F_2(\frac{3}{10})$ (Section 4 & Appendix 3). -/
theorem movingDiskHeadFlow_not_preserve_convexCombo :
    movingDiskHeadFlow 2 ((1 / 2 : ℝ) * (7 / 10 : ℝ) + (1 / 2 : ℝ) * (3 / 10 : ℝ)) ≠
      (1 / 2 : ℝ) * movingDiskHeadFlow 2 (7 / 10 : ℝ) +
        (1 / 2 : ℝ) * movingDiskHeadFlow 2 (3 / 10 : ℝ) := by
  intro h_eq
  unfold movingDiskHeadFlow at h_eq
  have he_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have he_lt_one : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hd1 : (4 / 5 - ((1 / 2 : ℝ) * (7 / 10) + (1 / 2) * (3 / 10))) / (3 / 5) +
      (1 - (4 / 5 - ((1 / 2 : ℝ) * (7 / 10) + (1 / 2) * (3 / 10))) / (3 / 5)) *
        Real.exp (-2) ≠ 0 := by linarith
  have hd2 : (4 / 5 - (7 / 10 : ℝ)) / (3 / 5) +
      (1 - (4 / 5 - (7 / 10 : ℝ)) / (3 / 5)) * Real.exp (-2) ≠ 0 := by linarith
  have hd3 : (4 / 5 - (3 / 10 : ℝ)) / (3 / 5) +
      (1 - (4 / 5 - (3 / 10 : ℝ)) / (3 / 5)) * Real.exp (-2) ≠ 0 := by linarith
  field_simp [hd1, hd2, hd3] at h_eq
  nlinarith [mul_pos he_pos (sub_pos.2 he_lt_one)]

/-- The Moving Disk state-vector flow $F_2$ does not preserve convex combinations on
`continuousCoinStates`:
$F_2(\frac{1}{2}\vec{Z}_1 + \frac{1}{2}\vec{Z}_2) \ne
\frac{1}{2} F_2(\vec{Z}_1) + \frac{1}{2} F_2(\vec{Z}_2)$ for
$\vec{Z}_1 = (0.7, 0.3, 0)$ and $\vec{Z}_2 = (0.3, 0.7, 0)$ (Section 4 & Appendix 3). -/
theorem movingDiskStateFlow_not_preserve_convexCombo :
    movingDiskStateFlow 2
        ((1 / 2 : ℝ) • coinVec (7 / 10) (3 / 10) + (1 / 2 : ℝ) • coinVec (3 / 10) (7 / 10)) ≠
      (1 / 2 : ℝ) • movingDiskStateFlow 2 (coinVec (7 / 10) (3 / 10)) +
        (1 / 2 : ℝ) • movingDiskStateFlow 2 (coinVec (3 / 10) (7 / 10)) := by
  intro h_eq
  have hcoord := congr_fun h_eq (Sum.inl coinHeadsIdx)
  simp only [movingDiskStateFlow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coinVec_heads] at hcoord
  exact movingDiskHeadFlow_not_preserve_convexCombo hcoord

/-- **Section 4 (failure of (E4) for an oscillating threaded rod)**: There exists a continuous
trajectory $\gamma : \mathbb{R} \to \varPhi \subseteq \varphi(M, S)$ that returns to an
operational state ($\gamma(0) = \gamma(2) = \vec{Z}_F$) while visiting distinct states
thereafter ($\gamma(1) \ne \gamma(3)$), and therefore cannot be generated by any one-parameter
group $F_t$ either on $\varphi(M, S)$ or on `continuousCoinStates` via
$\gamma(t) = F_t(\gamma(0))$. -/
theorem oscillatingCoin_not_oneParamGroup :
    ∃ γ : ℝ → biasedCoinSetup.StateVec,
      Continuous γ ∧
      (∀ t : ℝ, γ t ∈ continuousCoinStates) ∧
      (¬ ∃ F : OneParamGroup biasedCoinSetup.phiPolytope, ∀ t : ℝ, γ t = F.flow t (γ 0)) ∧
      (¬ ∃ F : OneParamGroup continuousCoinStates, ∀ t : ℝ, γ t = F.flow t (γ 0)) := by
  let γ : ℝ → biasedCoinSetup.StateVec :=
    fun t ↦ coinVec (1 / 2 + (3 / 10) * Real.sin (Real.pi / 2 * t))
      (1 / 2 - (3 / 10) * Real.sin (Real.pi / 2 * t))
  have hcont : Continuous γ := by
    rw [continuous_pi_iff]
    rintro (⟨r, i⟩ | s)
    · fin_cases r; fin_cases i
      · change Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) + (3 / 10) * Real.sin (Real.pi / 2 * t))
        fun_prop
      · change Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) - (3 / 10) * Real.sin (Real.pi / 2 * t))
        fun_prop
    · simp only [γ, coinVec_inr]
      exact continuous_const
  have hmem : ∀ t : ℝ, γ t ∈ continuousCoinStates := fun t ↦ by
    refine mem_continuousCoinStates_iff.2
      ⟨1 / 2 + (3 / 10) * Real.sin (Real.pi / 2 * t), ⟨?_, ?_⟩, ?_⟩
    · have hsin : -1 ≤ Real.sin (Real.pi / 2 * t) := Real.neg_one_le_sin _
      linarith
    · have hsin : Real.sin (Real.pi / 2 * t) ≤ 1 := Real.sin_le_one _
      linarith
    · dsimp only [γ]; rw [coinVec_inj]; exact ⟨rfl, by ring⟩
  have h02 : γ 0 = γ 2 := by
    have hs0 : Real.pi / 2 * 0 = 0 := by ring
    have hs2 : Real.pi / 2 * 2 = Real.pi := by ring
    dsimp only [γ]
    rw [hs0, hs2, Real.sin_zero, Real.sin_pi]
  have h13_ne : γ 3 ≠ γ 1 := by
    intro h3_eq
    have hcoord := congr_fun h3_eq (Sum.inl coinHeadsIdx)
    have hs1 : Real.sin (Real.pi / 2 * 1) = 1 := by
      have : Real.pi / 2 * 1 = Real.pi / 2 := by ring
      rw [this, Real.sin_pi_div_two]
    have hs3 : Real.sin (Real.pi / 2 * 3) = -1 := by
      have : Real.pi / 2 * 3 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    simp only [γ, coinVec_heads, hs1, hs3] at hcoord
    linarith
  refine ⟨γ, hcont, hmem, ?_, ?_⟩
  · rintro ⟨F, hF⟩
    have h0 : γ 0 ∈ biasedCoinSetup.phiPolytope :=
      continuousCoinStates_subset_phiPolytope (hmem 0)
    have h3_eq : γ 3 = γ 1 := by
      calc
        γ 3 = F.flow (2 + 1) (γ 0) := by simpa [show (2 + 1 : ℝ) = 3 by norm_num] using hF 3
        _ = F.flow 1 (F.flow 2 (γ 0)) := F.flow_add 1 2 (γ 0) h0
        _ = F.flow 1 (γ 2) := by rw [← hF 2]
        _ = F.flow 1 (γ 0) := by rw [← h02]
        _ = γ 1 := (hF 1).symm
    exact h13_ne h3_eq
  · rintro ⟨F, hF⟩
    have h0 : γ 0 ∈ continuousCoinStates := hmem 0
    have h3_eq : γ 3 = γ 1 := by
      calc
        γ 3 = F.flow (2 + 1) (γ 0) := by simpa [show (2 + 1 : ℝ) = 3 by norm_num] using hF 3
        _ = F.flow 1 (F.flow 2 (γ 0)) := F.flow_add 1 2 (γ 0) h0
        _ = F.flow 1 (γ 2) := by rw [← hF 2]
        _ = F.flow 1 (γ 0) := by rw [← h02]
        _ = γ 1 := (hF 1).symm
    exact h13_ne h3_eq

end MovingDisk

end Papers.arxiv_2309_01928
