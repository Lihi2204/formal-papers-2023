module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Rolfes, Robert Schüler, Marc Christian
   Zimmermann, "Bounds on polarization problems on compact sets via mixed integer programming",
   arXiv:2303.10101, https://arxiv.org/abs/2303.10101. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Basic
public import Papers.arxiv_2303_10101.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Control Functions, Semi-Infinite Reformulation, and Nets

Section 3.1 (preliminaries) of Jan Rolfes, Robert Schüler, and Marc Christian Zimmermann,
*Bounds on polarization problems on compact sets via mixed integer programming* (arXiv:2303.10101):

- **Semi-infinite reformulation (`prob:original`)**: projection of unconstrained configurations onto
  the compact convex hull $\mathrm{conv}(A)$ increases radial polarization, so
  $\mathcal{P}_f(A)$ equals the supremum over $C \in \multibinom{\mathrm{conv}(A)}{N}$, and for
  compact nonempty $A$ this supremum is attained (`IsGreatest` for both `maxPolarization` and the
  $(x, C)$ semi-infinite program).
- **Control function families**: `IsControlFamily` with global Lipschitz control functions, the
  canonical local control family `canonicalControl` (exact Section 3.1 Proposition), and joint
  continuity of $(c, p, \varepsilon) \mapsto g_{c, p}(\varepsilon)$ for `canonicalControl` together
  with its uniform convergence to $0$ as $\varepsilon \to 0^+$ on $\mathrm{conv}(A) \times A$.
- **Sampling nets**: `IsEpsNet`, `IsOrderEpsNet`, finite existence of $\varepsilon$-nets and
  $(\varepsilon, k)$-nets on compact nonempty sets, and nearest-point selection inside finite
  nonempty sets.

## Main declarations

- `sipFeasible`, `isGreatest_maxPolarization`, `isGreatest_sip`
- `IsControlFamily`, `isControlFamily_lipschitz`, `canonicalControlHat`, `canonicalControl`,
  `isControlFamily_canonicalControl`, `continuous_canonicalControl`,
  `tendsto_sSup_canonicalControl_zero`
- `IsEpsNet`, `IsOrderEpsNet`, `exists_isEpsNet`, `exists_isOrderEpsNet`,
  `exists_closest_in_finset`

## Source correspondence

- Section 3.1 (`sn-article.tex`, lines 348–413, 444–479, 522–530):
  Eq. (3) (`prob:original`), control functions definition (Definition 3.1), Lipschitz example,
  canonical Proposition 3.2, Definition 3.6 (`def:k_order_eps_net`).

## Formalization Notes

- In Definition 3.1 (`sn-article.tex:369`), item 4 literally writes "for all $p \in A$";
  `IsControlFamily` formalizes the intended varying point $p' \in A$.
-/

public section

namespace Papers.arxiv_2303_10101

open Set Metric Filter Topology

variable {n : ℕ}

section SIPReformulation

/-- Projection onto a nonempty compact convex set $K = \mathrm{conv}(A)$ decreases Euclidean
distances to every point $p \in K$. -/
private theorem exists_proj_dist_le {K : Set (EuclideanSpace ℝ (Fin n))} (hKne : K.Nonempty)
    (hKcpt : IsCompact K) (hKconv : Convex ℝ K) (c : EuclideanSpace ℝ (Fin n)) :
    ∃ c' ∈ K, ∀ p ∈ K, dist p c' ≤ dist p c := by
  obtain ⟨c', hc'K, hc'min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hKne hKcpt.isComplete hKconv c
  have hinner : ∀ p ∈ K, inner ℝ (c - c') (p - c') ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hKconv hc'K).1 hc'min
  refine ⟨c', hc'K, fun p hp ↦ ?_⟩
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm]
  have hsq : ‖p - c‖ ^ 2 = ‖p - c'‖ ^ 2 - 2 * inner ℝ (c - c') (p - c') + ‖c - c'‖ ^ 2 := by
    have hdiff : p - c = (p - c') - (c - c') := by abel
    rw [hdiff, norm_sub_sq_real, real_inner_comm (p - c') (c - c')]
  have hle0 : inner ℝ (c - c') (p - c') ≤ 0 := hinner p hp
  have hpos : 0 ≤ ‖c - c'‖ ^ 2 := sq_nonneg _
  nlinarith

private theorem exists_config_convexHull_ge_polarization {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAcpt : IsCompact A)
    {N : ℕ} (C : Multiset (EuclideanSpace ℝ (Fin n))) (hC : C.card = N) :
    ∃ C' ∈ multisetConfig (convexHull ℝ A) N, polarization f A C ≤ polarization f A C' := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ A
  have hKne : K.Nonempty := hAne.mono (subset_convexHull ℝ A)
  have hKcpt : IsCompact K := hAcpt.convexHull
  have hKconv : Convex ℝ K := convex_convexHull ℝ A
  subst hC
  obtain ⟨ω, hω⟩ := exists_multisetOfFn_eq C
  have hproj : ∀ i : Fin C.card, ∃ c' ∈ K, ∀ p ∈ K, dist p c' ≤ dist p (ω i) :=
    fun i ↦ exists_proj_dist_le hKne hKcpt hKconv (ω i)
  choose ω' hω'K hω'dist using hproj
  refine ⟨multisetOfFn ω', multisetOfFn_mem_multisetConfig hω'K, ?_⟩
  refine le_polarization hAne fun p hpA ↦ ?_
  refine (polarization_le_potential (fun _ ht ↦ hf.nonneg ht) hpA C).trans ?_
  conv_lhs => rw [← hω]
  rw [potential_ofFn, potential_ofFn]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact hf.le_of_le dist_nonneg (hω'dist i p (subset_convexHull ℝ A hpA))

/-- Section 3.1 (`prob:original`): on compact nonempty $A$, the unconstrained maximal
polarization `maxPolarization f A N` is attained (`IsGreatest`) over multisets in
$\multibinom{\mathrm{conv}(A)}{N}$, and equals the global supremum over
$\multibinom{\mathbb{R}^n}{N}$. -/
theorem isGreatest_maxPolarization {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAcpt : IsCompact A) (N : ℕ) :
    ∃ C ∈ multisetConfig (convexHull ℝ A) N,
      IsGreatest (polarization f A '' multisetConfig (convexHull ℝ A) N) (polarization f A C) ∧
      IsGreatest (polarization f A '' multisetConfig Set.univ N) (polarization f A C) ∧
      polarization f A C = maxPolarization f A N := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ A
  have hKne : K.Nonempty := hAne.mono (subset_convexHull ℝ A)
  have hKcpt : IsCompact K := hAcpt.convexHull
  let S : Set (Fin N → EuclideanSpace ℝ (Fin n)) := Set.pi Set.univ fun _ ↦ K
  have hSne : S.Nonempty := ⟨fun _ ↦ hKne.some, fun _ _ ↦ hKne.some_mem⟩
  have hScpt : IsCompact S := isCompact_univ_pi fun _ ↦ hKcpt
  have hcont := continuous_polarization_ofFn hf.continuousOn (fun _ ht ↦ hf.nonneg ht) hAne hAcpt N
  obtain ⟨ω₀, hω₀S, hω₀max⟩ := hScpt.exists_isMaxOn hSne hcont.continuousOn
  let C₀ := multisetOfFn ω₀
  have hC₀_mem : C₀ ∈ multisetConfig K N := multisetOfFn_mem_multisetConfig fun i ↦ hω₀S i trivial
  have hmax_K : IsGreatest (polarization f A '' multisetConfig K N) (polarization f A C₀) := by
    refine ⟨mem_image_of_mem _ hC₀_mem, ?_⟩
    rintro _ ⟨C, hCK_mem, rfl⟩
    obtain ⟨hCcard, hCK⟩ := mem_multisetConfig.1 hCK_mem
    obtain ⟨ω, hω⟩ := exists_multisetOfFn_eq C
    subst hCcard
    have hωS : ω ∈ S := fun i _ ↦ hCK (ω i) (hω ▸ mem_multisetOfFn.2 ⟨i, rfl⟩)
    simpa [C₀, hω] using hω₀max hωS
  have hmax_univ :
      IsGreatest (polarization f A '' multisetConfig Set.univ N) (polarization f A C₀) := by
    refine ⟨mem_image_of_mem _ (mem_multisetConfig.2
      ⟨(mem_multisetConfig.1 hC₀_mem).1, fun _ _ ↦ Set.mem_univ _⟩), ?_⟩
    rintro _ ⟨C, hCuniv, rfl⟩
    obtain ⟨hCcard, _⟩ := mem_multisetConfig.1 hCuniv
    obtain ⟨C', hC', hle⟩ := exists_config_convexHull_ge_polarization hf hAne hAcpt C hCcard
    exact hle.trans (hmax_K.2 (mem_image_of_mem _ hC'))
  refine ⟨C₀, hC₀_mem, hmax_K, hmax_univ, ?_⟩
  rw [maxPolarization_def]
  exact hmax_univ.csSup_eq.symm

/-- Feasible set for the semi-infinite reformulation Eq. (3) (`prob:original`): pairs $(x, C)$
with $C \in \multibinom{\mathrm{conv}(A)}{N}$ and $x \le U_{f, A}(p, C)$ for all $p \in A$. -/
def sipFeasible (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ) :
    Set (ℝ × Multiset (EuclideanSpace ℝ (Fin n))) :=
  {q | q.2 ∈ multisetConfig (convexHull ℝ A) N ∧ ∀ p ∈ A, q.1 ≤ potential f p q.2}

@[simp, grind =]
theorem mem_sipFeasible {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    {q : ℝ × Multiset (EuclideanSpace ℝ (Fin n))} :
    q ∈ sipFeasible f A N ↔
      q.2 ∈ multisetConfig (convexHull ℝ A) N ∧ ∀ p ∈ A, q.1 ≤ potential f p q.2 := Iff.rfl

/-- Section 3.1 (`prob:original`): the objective $x$ over `sipFeasible f A N` attains its maximum
`maxPolarization f A N`. -/
theorem isGreatest_sip {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAcpt : IsCompact A) (N : ℕ) :
    IsGreatest (Prod.fst '' sipFeasible f A N) (maxPolarization f A N) := by
  obtain ⟨C₀, hC₀_mem, _, _, hC₀_eq⟩ := isGreatest_maxPolarization hf hAne hAcpt N
  refine ⟨⟨(maxPolarization f A N, C₀), ⟨hC₀_mem, fun p hp ↦ ?_⟩, rfl⟩, ?_⟩
  · rw [← hC₀_eq]
    exact polarization_le_potential (fun _ ht ↦ hf.nonneg ht) hp C₀
  · rintro _ ⟨⟨x, C⟩, ⟨hC_mem, hx_le⟩, rfl⟩
    have hCcard := (mem_multisetConfig.1 hC_mem).1
    have hx_pol : x ≤ polarization f A C := le_polarization hAne hx_le
    exact hx_pol.trans (polarization_le_maxPolarization hf hAne hCcard)

end SIPReformulation

section ControlFunctions

/-- A family of control functions $g_{c, p} : \mathbb{R}_+ \to \mathbb{R}_+$ with respect to
$f$ and $A$ (Section 3.1 Definition): $g_{c, p}(0) = 0$, $g_{c, p}$ is continuous and nondecreasing
on $[0, \infty)$, and $g_{c, p}$ bounds both $c$- and $p$-increments of $f(\|c - p\|)$. -/
def IsControlFamily (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ c ∈ convexHull ℝ A, ∀ p ∈ A,
    g c p 0 = 0 ∧
    ContinuousOn (g c p) (Ici 0) ∧
    MonotoneOn (g c p) (Ici 0) ∧
    (∀ c' ∈ convexHull ℝ A, |f (dist c p) - f (dist c' p)| ≤ g c p (dist c c')) ∧
    (∀ p' ∈ A, |f (dist c p) - f (dist c p')| ≤ g c p (dist p p'))

theorem isControlFamily_iff {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsControlFamily f A g ↔
      ∀ c ∈ convexHull ℝ A, ∀ p ∈ A,
        g c p 0 = 0 ∧
        ContinuousOn (g c p) (Ici 0) ∧
        MonotoneOn (g c p) (Ici 0) ∧
        (∀ c' ∈ convexHull ℝ A, |f (dist c p) - f (dist c' p)| ≤ g c p (dist c c')) ∧
        (∀ p' ∈ A, |f (dist c p) - f (dist c p')| ≤ g c p (dist p p')) := Iff.rfl

namespace IsControlFamily

variable {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
variable {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}

theorem map_zero (hg : IsControlFamily f A g) {c p : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ convexHull ℝ A) (hp : p ∈ A) : g c p 0 = 0 :=
  (hg c hc p hp).1

theorem continuousOn (hg : IsControlFamily f A g) {c p : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ convexHull ℝ A) (hp : p ∈ A) : ContinuousOn (g c p) (Ici 0) :=
  (hg c hc p hp).2.1

theorem monotoneOn (hg : IsControlFamily f A g) {c p : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ convexHull ℝ A) (hp : p ∈ A) : MonotoneOn (g c p) (Ici 0) :=
  (hg c hc p hp).2.2.1

theorem nonneg (hg : IsControlFamily f A g) {c p : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ convexHull ℝ A) (hp : p ∈ A) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g c p t := by
  rw [← hg.map_zero hc hp]
  exact (hg.monotoneOn hc hp) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

theorem dist_left_le (hg : IsControlFamily f A g) {c c' p : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ convexHull ℝ A) (hc' : c' ∈ convexHull ℝ A) (hp : p ∈ A) :
    |f (dist c p) - f (dist c' p)| ≤ g c p (dist c c') :=
  (hg c hc p hp).2.2.2.1 c' hc'

theorem dist_right_le (hg : IsControlFamily f A g) {c p p' : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ convexHull ℝ A) (hp : p ∈ A) (hp' : p' ∈ A) :
    |f (dist c p) - f (dist c p')| ≤ g c p (dist p p') :=
  (hg c hc p hp).2.2.2.2 p' hp'

end IsControlFamily

/-- Section 3.1 Lipschitz example: if $|f(s) - f(t)| \le L |s - t|$ for all $s, t \ge 0$ (with
$L \ge 0$), then $g_{c, p}(\varepsilon) = L \varepsilon$ is a valid family of control functions.
-/
theorem isControlFamily_lipschitz {f : ℝ → ℝ} (A : Set (EuclideanSpace ℝ (Fin n)))
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ s ≥ 0, ∀ t ≥ 0, |f s - f t| ≤ L * |s - t|) :
    IsControlFamily f A (fun _ _ ε ↦ L * ε) := by
  intro c _ p _
  refine ⟨by ring, by fun_prop, ?_, fun c' _ ↦ ?_, fun p' _ ↦ ?_⟩
  · intro s _ t _ hst
    exact mul_le_mul_of_nonneg_left hst hL
  · refine (hlip _ dist_nonneg _ dist_nonneg).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hL
    rw [dist_comm c p, dist_comm c' p]
    simpa [dist_comm c p, dist_comm c' p] using abs_dist_sub_le c c' p
  · refine (hlip _ dist_nonneg _ dist_nonneg).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hL
    rw [dist_comm c p, dist_comm c p']
    exact abs_dist_sub_le p p' c

/-- Auxiliary function $\hat{g}_{c, p}(x)$ from the Section 3.1 control-function Proposition. -/
noncomputable def canonicalControlHat (f : ℝ → ℝ)
    (c p : EuclideanSpace ℝ (Fin n)) (x : ℝ) : ℝ :=
  if x < -dist c p then f 0 - f (dist c p) else |f (dist c p + x) - f (dist c p)|

theorem canonicalControlHat_def (f : ℝ → ℝ) (c p : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    canonicalControlHat f c p x =
      if x < -dist c p then f 0 - f (dist c p) else |f (dist c p + x) - f (dist c p)| := by rfl

/-- Canonical local control function $g_{c, p}(\varepsilon) = \max(\hat{g}_{c, p}(\varepsilon),
\hat{g}_{c, p}(-\varepsilon))$ from the Section 3.1 Proposition. -/
noncomputable def canonicalControl (f : ℝ → ℝ)
    (c p : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℝ :=
  max (canonicalControlHat f c p ε) (canonicalControlHat f c p (-ε))

theorem canonicalControl_def (f : ℝ → ℝ) (c p : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    canonicalControl f c p ε =
      max (canonicalControlHat f c p ε) (canonicalControlHat f c p (-ε)) := by rfl

@[simp]
theorem canonicalControl_zero (f : ℝ → ℝ) (c p : EuclideanSpace ℝ (Fin n)) :
    canonicalControl f c p 0 = 0 := by
  simp only [canonicalControl, canonicalControlHat, neg_zero]
  split_ifs with h
  · exfalso
    linarith [dist_nonneg (x := c) (y := p)]
  · simp

private lemma canonicalControlHat_eq_abs_max {f : ℝ → ℝ} (hfanti : AntitoneOn f (Ici 0))
    (c p : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    canonicalControlHat f c p x = |f (max 0 (dist c p + x)) - f (dist c p)| := by
  simp only [canonicalControlHat]
  split_ifs with h
  · have hmax : max 0 (dist c p + x) = 0 := max_eq_left (by linarith)
    rw [hmax, abs_of_nonneg]
    exact sub_nonneg.mpr (hfanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr dist_nonneg) dist_nonneg)
  · have hmax : max 0 (dist c p + x) = dist c p + x := max_eq_right (by linarith)
    rw [hmax]

private lemma canonicalControlHat_antitone_nonpos {f : ℝ → ℝ} (hfanti : AntitoneOn f (Ici 0))
    (c p : EuclideanSpace ℝ (Fin n)) :
    AntitoneOn (canonicalControlHat f c p) (Iic 0) := by
  intro x hx y hy hxy
  rw [canonicalControlHat_eq_abs_max hfanti, canonicalControlHat_eq_abs_max hfanti]
  have hx0 : max 0 (dist c p + x) ≤ dist c p := max_le dist_nonneg (by linarith [mem_Iic.1 hx])
  have hy0 : max 0 (dist c p + y) ≤ dist c p := max_le dist_nonneg (by linarith [mem_Iic.1 hy])
  have hle : max 0 (dist c p + x) ≤ max 0 (dist c p + y) := max_le_max le_rfl (by linarith)
  have hfx := hfanti (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr dist_nonneg) hx0
  have hfy := hfanti (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr dist_nonneg) hy0
  have hfy_le_fx := hfanti (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _)) hle
  rw [abs_of_nonneg (sub_nonneg.mpr hfy), abs_of_nonneg (sub_nonneg.mpr hfx)]
  linarith

private lemma canonicalControlHat_monotone_nonneg {f : ℝ → ℝ} (hfanti : AntitoneOn f (Ici 0))
    (c p : EuclideanSpace ℝ (Fin n)) :
    MonotoneOn (canonicalControlHat f c p) (Ici 0) := by
  intro x hx y hy hxy
  rw [canonicalControlHat_eq_abs_max hfanti, canonicalControlHat_eq_abs_max hfanti]
  have hx0 : dist c p ≤ dist c p + x := by linarith [mem_Ici.1 hx]
  have hy0 : dist c p ≤ dist c p + y := by linarith [mem_Ici.1 hy]
  rw [max_eq_right (dist_nonneg.trans hx0), max_eq_right (dist_nonneg.trans hy0)]
  have hfx := hfanti (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr (dist_nonneg.trans hx0)) hx0
  have hfy := hfanti (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr (dist_nonneg.trans hy0)) hy0
  have hfy_le_fx := hfanti (mem_Ici.mpr (dist_nonneg.trans hx0))
    (mem_Ici.mpr (dist_nonneg.trans hy0)) (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hfx), abs_of_nonpos (sub_nonpos.mpr hfy)]
  linarith

private lemma abs_f_dist_sub_le_canonicalControl {f : ℝ → ℝ} (hfanti : AntitoneOn f (Ici 0))
    (a b₁ b₂ : EuclideanSpace ℝ (Fin n)) :
    |f (dist a b₁) - f (dist a b₂)| ≤ canonicalControl f a b₁ (dist b₁ b₂) := by
  by_cases hle : dist a b₁ ≤ dist a b₂
  · have hf_le : f (dist a b₂) ≤ f (dist a b₁) :=
      hfanti (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr dist_nonneg) hle
    have htri : dist a b₂ ≤ dist a b₁ + dist b₁ b₂ := dist_triangle a b₁ b₂
    have hf_tri : f (dist a b₁ + dist b₁ b₂) ≤ f (dist a b₂) :=
      hfanti (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr (by positivity)) htri
    have hf_self : f (dist a b₁ + dist b₁ b₂) ≤ f (dist a b₁) :=
      hfanti (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr (by positivity))
        (by linarith [dist_nonneg (x := b₁) (y := b₂)])
    rw [abs_of_nonneg (sub_nonneg.mpr hf_le)]
    calc f (dist a b₁) - f (dist a b₂)
        ≤ f (dist a b₁) - f (dist a b₁ + dist b₁ b₂) := by linarith
      _ = |f (dist a b₁ + dist b₁ b₂) - f (dist a b₁)| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hf_self)]; ring
      _ = canonicalControlHat f a b₁ (dist b₁ b₂) := by
          rw [canonicalControlHat_eq_abs_max hfanti]
          rw [max_eq_right (by positivity)]
      _ ≤ canonicalControl f a b₁ (dist b₁ b₂) := le_max_left _ _
  · push Not at hle
    have hf_le : f (dist a b₁) ≤ f (dist a b₂) :=
      hfanti (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr dist_nonneg) hle.le
    have htri : dist a b₁ - dist b₁ b₂ ≤ dist a b₂ := by
      have := dist_triangle a b₂ b₁
      rw [dist_comm b₂ b₁] at this
      linarith
    have hm : max 0 (dist a b₁ + -dist b₁ b₂) ≤ dist a b₂ :=
      max_le dist_nonneg (by linarith)
    have hf_tri : f (dist a b₂) ≤ f (max 0 (dist a b₁ + -dist b₁ b₂)) :=
      hfanti (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr dist_nonneg) hm
    have hf_self : f (dist a b₁) ≤ f (max 0 (dist a b₁ + -dist b₁ b₂)) :=
      hfanti (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr dist_nonneg)
        (max_le dist_nonneg (by linarith [dist_nonneg (x := b₁) (y := b₂)]))
    rw [abs_of_nonpos (sub_nonpos.mpr hf_le)]
    calc -(f (dist a b₁) - f (dist a b₂))
        = f (dist a b₂) - f (dist a b₁) := by ring
      _ ≤ f (max 0 (dist a b₁ + -dist b₁ b₂)) - f (dist a b₁) := by linarith
      _ = canonicalControlHat f a b₁ (-dist b₁ b₂) := by
          rw [canonicalControlHat_eq_abs_max hfanti, abs_of_nonneg (sub_nonneg.mpr hf_self)]
      _ ≤ canonicalControl f a b₁ (dist b₁ b₂) := le_max_right _ _

/-- Joint continuity of $(c, p, \varepsilon) \mapsto \mathrm{canonicalControl}\, f\, c\, p\,
\varepsilon$ on $(\mathbb{R}^n \times \mathbb{R}^n) \times \mathbb{R}$ when $f$ is continuous and
nonincreasing on $[0, \infty)$. -/
theorem continuous_canonicalControl {f : ℝ → ℝ} (hfcont : ContinuousOn f (Ici 0))
    (hfanti : AntitoneOn f (Ici 0)) :
    Continuous (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
      canonicalControl f q.1.1 q.1.2 q.2) := by
  have hhat : ∀ s : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ) → ℝ,
      Continuous s → Continuous (fun q ↦ canonicalControlHat f q.1.1 q.1.2 (s q)) := by
    intro s hs
    have heq : (fun q ↦ canonicalControlHat f q.1.1 q.1.2 (s q)) =
        fun q ↦ |f (max 0 (dist q.1.1 q.1.2 + s q)) - f (dist q.1.1 q.1.2)| := by
      ext q
      exact canonicalControlHat_eq_abs_max hfanti _ _ _
    rw [heq]
    have h1 : Continuous (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        f (max 0 (dist q.1.1 q.1.2 + s q))) :=
      hfcont.comp_continuous (continuous_const.max
        (((continuous_fst.comp continuous_fst).dist (continuous_snd.comp continuous_fst)).add hs))
        fun _ ↦ mem_Ici.mpr (le_max_left _ _)
    have h2 : Continuous (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        f (dist q.1.1 q.1.2)) :=
      hfcont.comp_continuous
        ((continuous_fst.comp continuous_fst).dist (continuous_snd.comp continuous_fst))
        fun _ ↦ mem_Ici.mpr dist_nonneg
    exact (h1.sub h2).abs
  exact (hhat _ continuous_snd).max (hhat _ continuous_snd.neg)

/-- Section 3.1 Proposition: for $f$ continuous and nonincreasing on $[0, \infty)$,
`canonicalControl f` is a valid family of control functions for any $A \subseteq \mathbb{R}^n$.
-/
theorem isControlFamily_canonicalControl {f : ℝ → ℝ} (hfcont : ContinuousOn f (Ici 0))
    (hfanti : AntitoneOn f (Ici 0)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsControlFamily f A (canonicalControl f) := by
  intro c _ p _
  refine ⟨canonicalControl_zero f c p, ?_, ?_, fun c' _ ↦ ?_, fun p' _ ↦ ?_⟩
  · have hpair : Continuous (fun ε : ℝ ↦ ((c, p), ε)) :=
      continuous_const.prodMk continuous_id
    exact ((continuous_canonicalControl (n := n) hfcont hfanti).comp hpair).continuousOn
  · intro x hx y hy hxy
    have hx' : -y ≤ -x := neg_le_neg hxy
    have h1 := canonicalControlHat_monotone_nonneg hfanti c p hx hy hxy
    have h2 := canonicalControlHat_antitone_nonpos hfanti c p
      (mem_Iic.mpr (neg_nonpos.mpr (mem_Ici.1 hy)))
      (mem_Iic.mpr (neg_nonpos.mpr (mem_Ici.1 hx))) hx'
    exact max_le_max h1 h2
  · have h := abs_f_dist_sub_le_canonicalControl hfanti p c c'
    simp only [canonicalControl, canonicalControlHat, dist_comm p c, dist_comm p c'] at h ⊢
    exact h
  · exact abs_f_dist_sub_le_canonicalControl hfanti c p p'

/-- Uniform convergence at $\varepsilon = 0$: on compact nonempty $A$,
$\sup_{c \in \mathrm{conv}(A),\, p \in A} \mathrm{canonicalControl}\, f\, c\, p\, \varepsilon$
tends to $0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_sSup_canonicalControl_zero {f : ℝ → ℝ} (hfcont : ContinuousOn f (Ici 0))
    (hfanti : AntitoneOn f (Ici 0))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAcpt : IsCompact A) :
    Tendsto (fun ε : ℝ ↦
        sSup ((fun cp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          canonicalControl f cp.1 cp.2 ε) '' (convexHull ℝ A ×ˢ A)))
      (𝓝[≥] 0) (𝓝 0) := by
  let K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := convexHull ℝ A ×ˢ A
  have hKcpt : IsCompact K := hAcpt.convexHull.prod hAcpt
  have hKne : K.Nonempty := (hAne.mono (subset_convexHull ℝ A)).prod hAne
  have hcont := continuous_canonicalControl (n := n) hfcont hfanti
  rw [Metric.tendsto_nhds]
  intro η hη
  have hopen : ∀ cp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ∃ (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (δ : ℝ),
        IsOpen U ∧ cp ∈ U ∧ 0 < δ ∧
        ∀ cp' ∈ U, ∀ ε ∈ Icc (0 : ℝ) δ, |canonicalControl f cp'.1 cp'.2 ε| < η := by
    intro cp
    have hcont_at : ContinuousAt
        (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
          canonicalControl f q.1.1 q.1.2 q.2) (cp, 0) := hcont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨r, hr, hr_ball⟩ := hcont_at η hη
    refine ⟨Metric.ball cp (r / 2), r / 2, isOpen_ball, mem_ball_self (half_pos hr), half_pos hr,
      fun cp' hcp' ε hε ↦ ?_⟩
    have hdist : dist (cp', ε) (cp, (0 : ℝ)) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨hcp'.trans (half_lt_self hr), ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hε.1]
      exact hε.2.trans_lt (half_lt_self hr)
    simpa [canonicalControl_zero] using hr_ball hdist
  choose U δ hU_open hcp_U hδ_pos hU_bound using hopen
  obtain ⟨t, ht_sub⟩ := hKcpt.elim_finite_subcover U hU_open fun cp _ ↦ mem_iUnion.2 ⟨cp, hcp_U cp⟩
  have ht_ne : t.Nonempty := by
    obtain ⟨cp, hcp⟩ := hKne
    obtain ⟨cp', hcp', _⟩ := mem_iUnion₂.1 (ht_sub hcp)
    exact ⟨cp', hcp'⟩
  obtain ⟨cp_min, _, hδ_min⟩ := t.exists_min_image δ ht_ne
  set δ₀ : ℝ := δ cp_min
  have hδ₀_pos : 0 < δ₀ := hδ_pos cp_min
  rw [Filter.Eventually, nhdsWithin, Filter.mem_inf_principal]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀_pos] with ε hε_ball hε_nonneg
  have hε0 : 0 ≤ ε := mem_Ici.1 hε_nonneg
  have hε_le : ε ≤ δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hε0] at hε_ball
    exact hε_ball.le
  have hbd_val : ∀ cp ∈ K, canonicalControl f cp.1 cp.2 ε < η := by
    intro cp hcp
    obtain ⟨cp', hcp'_t, hcp_U'⟩ := mem_iUnion₂.1 (ht_sub hcp)
    have hle_δ : ε ≤ δ cp' := hε_le.trans (hδ_min cp' hcp'_t)
    exact (abs_lt.mp (hU_bound cp' cp hcp_U' ε ⟨hε0, hle_δ⟩)).2
  have hsup_lt : sSup ((fun cp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      canonicalControl f cp.1 cp.2 ε) '' K) < η := by
    have hcont_K : ContinuousOn
        (fun cp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          canonicalControl f cp.1 cp.2 ε) K :=
      (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn
    obtain ⟨cp_max, hcp_max_K, hmax_isMax⟩ := hKcpt.exists_isMaxOn hKne hcont_K
    have hsup_eq : sSup ((fun cp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        canonicalControl f cp.1 cp.2 ε) '' K) = canonicalControl f cp_max.1 cp_max.2 ε := by
      refine IsGreatest.csSup_eq ⟨mem_image_of_mem _ hcp_max_K, ?_⟩
      rintro _ ⟨cp, hcp, rfl⟩
      exact hmax_isMax hcp
    rw [hsup_eq]
    exact hbd_val cp_max hcp_max_K
  have hsup_nonneg : 0 ≤ sSup ((fun cp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      canonicalControl f cp.1 cp.2 ε) '' K) := by
    obtain ⟨cp₀, hcp₀⟩ := hKne
    have h0 : 0 ≤ canonicalControl f cp₀.1 cp₀.2 ε :=
      (isControlFamily_canonicalControl hfcont hfanti A).nonneg hcp₀.1 hcp₀.2 hε0
    have hbdd : BddAbove ((fun cp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        canonicalControl f cp.1 cp.2 ε) '' K) :=
      (hKcpt.image_of_continuousOn
        (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn).bddAbove
    exact h0.trans (le_csSup hbdd (mem_image_of_mem _ hcp₀))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  exact hsup_lt

end ControlFunctions

section Nets

/-- A finite subset $\Lambda \subset \mathbb{R}^n$ is an $\varepsilon$-net of $S$ if
$\Lambda \subseteq S$ and every $p \in S$ is within strict distance $< \varepsilon$ of some
point of $\Lambda$, defined via the canonical `Metric.IsEpsNet` carrier. -/
abbrev IsEpsNet (S : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (Λ : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ S ∧
    Metric.IsEpsNet ε S (Λ : Set (EuclideanSpace ℝ (Fin n)))

theorem isEpsNet_iff {S : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {Λ : Finset (EuclideanSpace ℝ (Fin n))} :
    IsEpsNet S ε Λ ↔
      (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ S ∧ ∀ p ∈ S, ∃ c ∈ Λ, dist p c < ε := by
  simp only [IsEpsNet, Metric.isEpsNet_def, Finset.mem_coe]

theorem isEpsNet_iff_isFiniteEpsNet {S : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {Λ : Finset (EuclideanSpace ℝ (Fin n))} :
    IsEpsNet S ε Λ ↔
      (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ S ∧
        Metric.IsFiniteEpsNet ε S (Λ : Set (EuclideanSpace ℝ (Fin n))) :=
  ⟨fun h ↦ ⟨h.1, Λ.finite_toSet, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

/-- Definition `def:k_order_eps_net`: a finite subset $\Lambda \subset \mathbb{R}^n$ is an
$(\varepsilon, k)$-net of $S$ if $\Lambda \subseteq S$ and every $p \in S$ has at least $k$
distinct points in $\Lambda$ within strict distance $< \varepsilon$. -/
def IsOrderEpsNet (S : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (k : ℕ)
    (Λ : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ S ∧
    ∀ p ∈ S, k ≤ (Λ.filter fun c ↦ dist c p < ε).card

theorem isOrderEpsNet_iff {S : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} {k : ℕ}
    {Λ : Finset (EuclideanSpace ℝ (Fin n))} :
    IsOrderEpsNet S ε k Λ ↔
      (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ S ∧
        ∀ p ∈ S, k ≤ (Λ.filter fun c ↦ dist c p < ε).card := Iff.rfl

theorem isEpsNet_iff_isOrderEpsNet_one {S : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {Λ : Finset (EuclideanSpace ℝ (Fin n))} :
    IsEpsNet S ε Λ ↔ IsOrderEpsNet S ε 1 Λ := by
  simp only [IsEpsNet, Metric.isEpsNet_def, IsOrderEpsNet, Nat.succ_le_iff, Finset.card_pos,
    Finset.Nonempty, Finset.mem_filter, Finset.mem_coe, dist_comm]

theorem IsEpsNet.nonempty {S : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {Λ : Finset (EuclideanSpace ℝ (Fin n))} (hS : S.Nonempty) (hΛ : IsEpsNet S ε Λ) :
    Λ.Nonempty := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨c, hc, _⟩ := hΛ.2 p hp
  exact ⟨c, hc⟩

theorem exists_closest_in_finset (Λ : Finset (EuclideanSpace ℝ (Fin n))) (hΛ : Λ.Nonempty)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c₀ ∈ Λ, ∀ c ∈ Λ, dist p c₀ ≤ dist p c :=
  Λ.exists_min_image (fun c ↦ dist p c) hΛ

/-- Every compact set $S \subseteq \mathbb{R}^n$ admits a finite $\varepsilon$-net $\Lambda
\subseteq S$ for every $\varepsilon > 0$. -/
theorem exists_isEpsNet {S : Set (EuclideanSpace ℝ (Fin n))} (hScpt : IsCompact S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : Finset (EuclideanSpace ℝ (Fin n)), IsEpsNet S ε Λ := by
  classical
  obtain ⟨Λ, hΛsub, hΛcov⟩ :=
    (Metric.totallyBounded_iff.1 hScpt.totallyBounded) (ε / 2) (half_pos hε)
  have hpick : ∀ c ∈ Λ, (S ∩ Metric.ball c (ε / 2)).Nonempty →
      ∃ s ∈ S, dist s c < ε / 2 := by
    rintro c _ ⟨s, hsS, hsc⟩
    exact ⟨s, hsS, mem_ball.1 hsc⟩
  let goodCenters : Finset (EuclideanSpace ℝ (Fin n)) :=
    hΛsub.toFinset.filter fun c ↦ (S ∩ Metric.ball c (ε / 2)).Nonempty
  have hgood_pick : ∀ c ∈ goodCenters, ∃ s ∈ S, dist s c < ε / 2 := by
    intro c hc
    exact hpick c (hΛsub.mem_toFinset.1 (Finset.mem_filter.1 hc).1) (Finset.mem_filter.1 hc).2
  choose s hsS hsc using fun c : {x // x ∈ goodCenters} ↦ hgood_pick c.1 c.2
  refine ⟨goodCenters.attach.image s, ?_, fun p hp ↦ ?_⟩
  · intro y hy
    simp only [Finset.coe_image, Finset.coe_attach, image_univ, mem_range] at hy
    obtain ⟨c, rfl⟩ := hy
    exact hsS c
  · obtain ⟨c, hcΛ, hpc⟩ := mem_iUnion₂.1 (hΛcov hp)
    have hne : (S ∩ Metric.ball c (ε / 2)).Nonempty := ⟨p, hp, hpc⟩
    have hc_good : c ∈ goodCenters := Finset.mem_filter.2 ⟨hΛsub.mem_toFinset.2 hcΛ, hne⟩
    refine ⟨s ⟨c, hc_good⟩, Finset.mem_image.2 ⟨⟨c, hc_good⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    calc dist p (s ⟨c, hc_good⟩)
        ≤ dist p c + dist c (s ⟨c, hc_good⟩) := dist_triangle _ _ _
      _ = dist p c + dist (s ⟨c, hc_good⟩) c := by rw [dist_comm c (s ⟨c, hc_good⟩)]
      _ < ε / 2 + ε / 2 := add_lt_add (mem_ball.1 hpc) (hsc ⟨c, hc_good⟩)
      _ = ε := add_halves ε

/-- When $S$ has no isolated points (or is convex with cardinality $\ge k$), every compact $S$ with
infinite ambient dimension/non-triviality admits an $(\varepsilon, k)$-net. Specifically, if
$S \subseteq \mathbb{R}^n$ is compact convex and either $k = 0$ or $S$ has at least two distinct
points (so every $\varepsilon$-ball around any $p \in S$ meets $S$ in infinitely many points), an
$(\varepsilon, k)$-net exists for every $\varepsilon > 0$ and $k \in \mathbb{N}$. -/
theorem exists_isOrderEpsNet {S : Set (EuclideanSpace ℝ (Fin n))} (hScpt : IsCompact S)
    (hSconv : Convex ℝ S) (k : ℕ) (hSnontriv : k = 0 ∨ ∃ x ∈ S, ∃ y ∈ S, x ≠ y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : Finset (EuclideanSpace ℝ (Fin n)), IsOrderEpsNet S ε k Λ := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨∅, by simp, fun _ _ ↦ Nat.zero_le _⟩
  have htwo : ∃ x ∈ S, ∃ y ∈ S, x ≠ y := hSnontriv.resolve_left hk_pos.ne'
  obtain ⟨x₀, hx₀S, y₀, hy₀S, hxy⟩ := htwo
  obtain ⟨Λ₀, hΛ₀⟩ := exists_isEpsNet hScpt (half_pos hε)
  have hpt_cluster : ∀ c ∈ Λ₀, ∃ F : Finset (EuclideanSpace ℝ (Fin n)),
      (F : Set (EuclideanSpace ℝ (Fin n))) ⊆ S ∧ F.card = k ∧
      ∀ z ∈ F, dist z c < ε / 2 := by
    intro c hc
    have hcS : c ∈ S := hΛ₀.1 hc
    let w : EuclideanSpace ℝ (Fin n) := if c ≠ x₀ then x₀ else y₀
    have hwS : w ∈ S := by
      dsimp [w]
      split_ifs <;> assumption
    have hwc : w ≠ c := by
      by_cases h : c ≠ x₀
      · simp [w, h, h.symm]
      · push Not at h
        subst h
        simp [w, hxy.symm]
    have hw_dist : 0 < dist w c := dist_pos.mpr hwc
    let t : Fin k → ℝ := fun i ↦ min 1 (ε / (4 * dist w c)) * (((i : ℕ) + 1 : ℝ) / (k : ℝ))
    let f : Fin k → EuclideanSpace ℝ (Fin n) := fun i ↦ AffineMap.lineMap c w (t i)
    have ht_mem : ∀ i : Fin k, t i ∈ Icc (0 : ℝ) 1 := by
      intro i
      have hi1 : (i : ℕ) + 1 ≤ k := i.isLt
      have hik : ((i : ℕ) + 1 : ℝ) / (k : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).2 (by exact_mod_cast hi1)
      have hik0 : 0 ≤ ((i : ℕ) + 1 : ℝ) / (k : ℝ) := by positivity
      have hm1 : 0 ≤ min 1 (ε / (4 * dist w c)) := le_min zero_le_one (by positivity)
      have hm2 : min 1 (ε / (4 * dist w c)) ≤ 1 := min_le_left _ _
      refine ⟨mul_nonneg hm1 hik0, ?_⟩
      calc min 1 (ε / (4 * dist w c)) * (((i : ℕ) + 1 : ℝ) / (k : ℝ))
          ≤ 1 * 1 := mul_le_mul hm2 hik hik0 zero_le_one
        _ = 1 := one_mul 1
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hline : AffineMap.lineMap c w (t i) = AffineMap.lineMap c w (t j) := hij
      rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply] at hline
      have hsub := congrArg (· - c) hline
      simp only [vadd_eq_add, add_sub_cancel_right] at hsub
      have hsmul := smul_left_injective ℝ (vsub_ne_zero.mpr hwc) hsub
      have hm_pos : 0 < min 1 (ε / (4 * dist w c)) := lt_min zero_lt_one (by positivity)
      have hcast : ((i : ℕ) + 1 : ℝ) / (k : ℝ) = ((j : ℕ) + 1 : ℝ) / (k : ℝ) :=
        mul_left_cancel₀ hm_pos.ne' hsmul
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hij_nat : (i : ℕ) = (j : ℕ) := by
        have := (div_left_inj₀ hk0).1 hcast
        exact_mod_cast (add_right_cancel this)
      exact Fin.ext hij_nat
    refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hSconv.lineMap_mem hcS hwS (ht_mem i)
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    · intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨i, _, rfl⟩ := hz
      simp only [f, AffineMap.lineMap_apply, dist_eq_norm, vadd_eq_add, add_sub_cancel_right,
        norm_smul, vsub_eq_sub]
      have ht0 : 0 ≤ t i := (ht_mem i).1
      rw [Real.norm_of_nonneg ht0, ← dist_eq_norm w c]
      have hti_le : t i ≤ ε / (4 * dist w c) := by
        have hi1 : (i : ℕ) + 1 ≤ k := i.isLt
        have hik : ((i : ℕ) + 1 : ℝ) / (k : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).2 (by exact_mod_cast hi1)
        calc t i = min 1 (ε / (4 * dist w c)) * (((i : ℕ) + 1 : ℝ) / (k : ℝ)) := rfl
          _ ≤ min 1 (ε / (4 * dist w c)) * 1 :=
              mul_le_mul_of_nonneg_left hik (le_min zero_le_one (by positivity))
          _ = min 1 (ε / (4 * dist w c)) := mul_one _
          _ ≤ ε / (4 * dist w c) := min_le_right _ _
      calc t i * dist w c
          ≤ (ε / (4 * dist w c)) * dist w c := mul_le_mul_of_nonneg_right hti_le dist_nonneg
        _ = ε / 4 := by field_simp
        _ < ε / 2 := by linarith
  choose F hFS hFcard hFdist using hpt_cluster
  refine ⟨Λ₀.attach.biUnion fun ⟨c, hc⟩ ↦ F c hc, ?_, fun p hp ↦ ?_⟩
  · intro z hz
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach, mem_iUnion,
      Subtype.exists] at hz
    obtain ⟨c, hc, _, hzc⟩ := hz
    exact hFS c hc hzc
  · obtain ⟨c, hcΛ, hpc⟩ := hΛ₀.2 p hp
    have hsub : F c hcΛ ⊆ (Λ₀.attach.biUnion fun ⟨c', hc'⟩ ↦ F c' hc').filter
        fun z ↦ dist z p < ε := by
      intro z hz
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_biUnion.2 ⟨⟨c, hcΛ⟩, Finset.mem_attach _ _, hz⟩, ?_⟩
      calc dist z p ≤ dist z c + dist c p := dist_triangle z c p
        _ = dist z c + dist p c := by rw [dist_comm c p]
        _ < ε / 2 + ε / 2 := add_lt_add (hFdist c hcΛ z hz) hpc
        _ = ε := add_halves ε
    rw [← hFcard c hcΛ]
    exact Finset.card_le_card hsub

end Nets

end Papers.arxiv_2303_10101
