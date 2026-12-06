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

public import Papers.arxiv_2303_10101.Hierarchy
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Convergence of the Mixed Integer Programming Bounding Hierarchy

Section 3.2 (convergence results) of Jan Rolfes, Robert Schüler, and Marc Christian Zimmermann,
*Bounds on polarization problems on compact sets via mixed integer programming*
(arXiv:2303.10101):

- **Uniform control at zero**: `UniformControlAtZeroInP`, `UniformControlAtZeroInC`, and
  `UniformControlAtZero` provide the sharp equicontinuity-at-$0$ condition ensuring that the
  supremum envelopes $\sup_{p \in A} g_{c, p}(\varepsilon)$ and
  $\sup_{c \in \mathrm{conv}(A)} g_{c, p}(\varepsilon)$ vanish as $\varepsilon \to 0^+$, verified
  for both global Lipschitz families and the canonical local control family `canonicalControl f`.
- **Lower-bound convergence (`thm:lower_convergence`)**: accumulation points and optimal values of
  the lower-bound MIPs converge to the intermediate lower-bound program (for both integer and
  binary weights), with corollaries for `canonicalControl f` and Lipschitz control families.
- **Upper-bound convergence (`thm:upper_convergence`)**: accumulation points (in tuple
  representation $\omega \in (\mathrm{conv}(A))^N$) and optimal values of the upper-bound MIPs
  converge to the intermediate upper-bound program (for integer and binary weights), together with
  existence of accumulation points by compactness of $\mathrm{conv}(A)$.
- **Full convergence to $\mathcal{P}_f(A)$**: convergence of the intermediate programs, full
  integer MIPs, and binary MIPs to `maxPolarization f A N` as mesh widths vanish, and existence of
  arbitrarily tight finite-net MIP brackets (`exists_tight_mip_bounds`).

All proofs use standard Lean axioms only.

## Main declarations

- `UniformControlAtZeroInP`, `UniformControlAtZeroInC`, `UniformControlAtZero`,
  `uniformControlAtZero_lipschitz`, `uniformControlAtZero_canonicalControl`
- `thm_lower_convergence`, `tendsto_mipLowerVal`, `exists_mapClusterPt_mipLower`,
  `thm_lower_convergence_binary`, `tendsto_mipLowerBinaryVal`,
  `thm_lower_convergence_canonicalControl`, `thm_lower_convergence_lipschitz`
- `thm_upper_convergence`, `tendsto_mipUpperVal`, `exists_mapClusterPt_mipUpper`,
  `thm_upper_convergence_binary`, `tendsto_mipUpperBinaryVal`,
  `thm_upper_convergence_canonicalControl`, `thm_upper_convergence_lipschitz`
- `tendsto_mipLowerInterVal_maxPolarization`, `tendsto_mipUpperInterVal_maxPolarization`,
  `tendsto_mipLowerVal_maxPolarization`, `tendsto_mipUpperVal_maxPolarization`,
  `tendsto_mipLowerBinaryVal_maxPolarization`, `tendsto_mipUpperBinaryVal_maxPolarization`,
  `exists_tight_mip_bounds`

## Source correspondence

- Section 3.2 (`sn-article.tex`, lines 551–616):
  `thm:lower_convergence`, `thm:upper_convergence`, binary-variable remark (L613), and
  convergence of both bounding hierarchies to $\mathcal{P}_f(A)$ (L576–578, L615).

## Formalization Notes

Under the literal pointwise Section 3.1 control-family definition, $\sup_{p \in A} g_{c, p}$ and
$\sup_{c \in \mathrm{conv}(A)} g_{c, p}$ need not vanish as $\varepsilon \to 0^+$. The theorems
below state the sharp repaired hypotheses `UniformControlAtZeroInP`, `UniformControlAtZeroInC`,
and `UniformControlAtZero`, which hold automatically for `canonicalControl f` and Lipschitz
control families. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_10101

open Set Metric Filter Topology

variable {n : ℕ}

section UniformControl

/-- Uniform vanishing of $p \mapsto g_{c, p}(\varepsilon)$ at $\varepsilon = 0$ over $p \in A$
for a fixed center $c$. -/
def UniformControlAtZeroInP (A : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ p ∈ A, ∀ ε ∈ Icc (0 : ℝ) δ, g c p ε ≤ η

theorem uniformControlAtZeroInP_iff {A : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    UniformControlAtZeroInP A c g ↔
      ∀ η > 0, ∃ δ > 0, ∀ p ∈ A, ∀ ε ∈ Icc (0 : ℝ) δ, g c p ε ≤ η := Iff.rfl

/-- Uniform vanishing of $c \mapsto g_{c, p}(\varepsilon)$ at $\varepsilon = 0$ over
$c \in \mathrm{conv}(A)$ for a fixed evaluation point $p$. -/
def UniformControlAtZeroInC (A : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ c ∈ convexHull ℝ A, ∀ ε ∈ Icc (0 : ℝ) δ, g c p ε ≤ η

theorem uniformControlAtZeroInC_iff {A : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    UniformControlAtZeroInC A p g ↔
      ∀ η > 0, ∃ δ > 0, ∀ c ∈ convexHull ℝ A, ∀ ε ∈ Icc (0 : ℝ) δ, g c p ε ≤ η := Iff.rfl

/-- Joint uniform vanishing of $(c, p) \mapsto g_{c, p}(\varepsilon)$ at $\varepsilon = 0$ over
$\mathrm{conv}(A) \times A$. -/
def UniformControlAtZero (A : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ c ∈ convexHull ℝ A, ∀ p ∈ A, ∀ ε ∈ Icc (0 : ℝ) δ, g c p ε ≤ η

theorem uniformControlAtZero_iff {A : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    UniformControlAtZero A g ↔
      ∀ η > 0, ∃ δ > 0, ∀ c ∈ convexHull ℝ A, ∀ p ∈ A, ∀ ε ∈ Icc (0 : ℝ) δ, g c p ε ≤ η :=
  Iff.rfl

theorem UniformControlAtZero.inP {A : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h : UniformControlAtZero A g) {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ convexHull ℝ A) :
    UniformControlAtZeroInP A c g := fun η hη ↦ by
  obtain ⟨δ, hδ, hle⟩ := h η hη
  exact ⟨δ, hδ, fun p hp ε hε ↦ hle c hc p hp ε hε⟩

theorem UniformControlAtZero.inC {A : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h : UniformControlAtZero A g) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ A) :
    UniformControlAtZeroInC A p g := fun η hη ↦ by
  obtain ⟨δ, hδ, hle⟩ := h η hη
  exact ⟨δ, hδ, fun c hc ε hε ↦ hle c hc p hp ε hε⟩

/-- Global Lipschitz control families $g_{c, p}(\varepsilon) = L \varepsilon$ ($L \ge 0$) vanish
uniformly at $\varepsilon = 0$. -/
theorem uniformControlAtZero_lipschitz (A : Set (EuclideanSpace ℝ (Fin n)))
    {L : ℝ} (hL : 0 ≤ L) : UniformControlAtZero A (fun _ _ ε ↦ L * ε) := by
  intro η hη
  refine ⟨η / (L + 1), by positivity, fun _ _ _ _ ε hε ↦ ?_⟩
  have hL1 : 0 < L + 1 := by linarith
  calc L * ε ≤ L * (η / (L + 1)) := mul_le_mul_of_nonneg_left hε.2 hL
    _ ≤ (L + 1) * (η / (L + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = η := mul_div_cancel₀ η hL1.ne'

/-- On compact nonempty $A$, the canonical local control family `canonicalControl f` vanishes
uniformly at $\varepsilon = 0$ over $\mathrm{conv}(A) \times A$. -/
theorem uniformControlAtZero_canonicalControl {f : ℝ → ℝ} (hfcont : ContinuousOn f (Ici 0))
    (hfanti : AntitoneOn f (Ici 0)) {A : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty)
    (hAcpt : IsCompact A) : UniformControlAtZero A (canonicalControl f) := by
  have ht := Metric.tendsto_nhdsWithin_nhds.1
    (tendsto_sSup_canonicalControl_zero hfcont hfanti hAne hAcpt)
  have hAcpt_conv : IsCompact (convexHull ℝ A) := hAcpt.convexHull
  obtain ⟨R₁, hR₁⟩ := hAcpt_conv.isBounded.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := hAcpt.isBounded.exists_norm_le
  let R : ℝ := max 0 R₁ + max 0 R₂
  have hR_dist : ∀ c ∈ convexHull ℝ A, ∀ p ∈ A, dist c p ≤ R := fun c hc p hp ↦ by
    calc dist c p = ‖c - p‖ := dist_eq_norm c p
      _ ≤ ‖c‖ + ‖p‖ := norm_sub_le c p
      _ ≤ R := add_le_add ((hR₁ c hc).trans (le_max_right 0 R₁))
          ((hR₂ p hp).trans (le_max_right 0 R₂))
  intro η hη
  obtain ⟨r, hr, hball⟩ := ht η hη
  refine ⟨r / 2, half_pos hr, fun c hc p hp ε hε ↦ ?_⟩
  have hdist : dist ε 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hε.1]
    exact hε.2.trans_lt (half_lt_self hr)
  have hsup_lt := hball (mem_Ici.mpr hε.1) hdist
  have hbdd : BddAbove ((fun cp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      canonicalControl f cp.1 cp.2 ε) '' (convexHull ℝ A ×ˢ A)) := by
    refine ⟨f 0 - f (R + ε), ?_⟩
    rintro _ ⟨⟨c', p'⟩, ⟨hc', hp'⟩, rfl⟩
    have hd : dist c' p' ≤ R := hR_dist c' hc' p' hp'
    have hdp_nn : 0 ≤ dist c' p' := dist_nonneg
    have hRε : 0 ≤ R + ε := by linarith [hε.1]
    have hdε : 0 ≤ dist c' p' + ε := by linarith [hε.1]
    have hf_d_le0 : f (dist c' p') ≤ f 0 :=
      hfanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hdp_nn) hdp_nn
    have hf_Rε_le_d : f (R + ε) ≤ f (dist c' p') :=
      hfanti (mem_Ici.mpr hdp_nn) (mem_Ici.mpr hRε) (by linarith [hε.1])
    dsimp only
    rw [canonicalControl_def]
    refine max_le ?_ ?_
    · rw [canonicalControlHat_def]
      split_ifs with hlt
      · linarith [hε.1]
      · have h1 : f (dist c' p' + ε) ≤ f (dist c' p') :=
          hfanti (mem_Ici.mpr hdp_nn) (mem_Ici.mpr hdε) (by linarith [hε.1])
        have h2 : f (R + ε) ≤ f (dist c' p' + ε) :=
          hfanti (mem_Ici.mpr hdε) (mem_Ici.mpr hRε) (by linarith)
        rw [abs_of_nonpos (sub_nonpos.mpr h1)]; linarith
    · rw [canonicalControlHat_def]
      split_ifs with hlt
      · linarith
      · have hnn : 0 ≤ dist c' p' + -ε := by linarith
        have h1 : f (dist c' p') ≤ f (dist c' p' + -ε) :=
          hfanti (mem_Ici.mpr hnn) (mem_Ici.mpr hdp_nn) (by linarith [hε.1])
        have h2 : f (dist c' p' + -ε) ≤ f 0 :=
          hfanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hnn) hnn
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  have hle_sup : canonicalControl f c p ε ≤
      sSup ((fun cp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        canonicalControl f cp.1 cp.2 ε) '' (convexHull ℝ A ×ˢ A)) :=
    le_csSup hbdd ⟨(c, p), ⟨hc, hp⟩, rfl⟩
  rw [Real.dist_eq, sub_zero] at hsup_lt
  exact hle_sup.trans ((le_abs_self _).trans hsup_lt.le)

end UniformControl

variable {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
variable {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}

section Helpers

private theorem IsEpsNet.pos_of_nonempty {S : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {Γ : Finset (EuclideanSpace ℝ (Fin n))} (hS : S.Nonempty) (hΓ : IsEpsNet S ε Γ) : 0 < ε := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨_, _, hdist⟩ := hΓ.2 p hp
  exact dist_nonneg.trans_lt hdist

private theorem IsOrderEpsNet.pos_of_nonempty {S : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} {N : ℕ}
    {Λ : Finset (EuclideanSpace ℝ (Fin n))} (hS : S.Nonempty) (hN : 0 < N)
    (hΛ : IsOrderEpsNet S ε N Λ) : 0 < ε := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (lt_of_lt_of_le hN ((isOrderEpsNet_iff.1 hΛ).2 p hp))
  exact dist_nonneg.trans_lt (Finset.mem_filter.1 hc).2

private theorem nonempty_or_zero_of_sum_eq {Λ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    {y : Λ → ℕ} (hy : ∑ c : Λ, y c = N) : Λ.Nonempty ∨ N = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Or.inr rfl
  · left; by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp at hy; omega

private theorem le_card_of_binary_sum_eq {Λ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    {y : Λ → ℕ} (hbin : ∀ c : Λ, y c ≤ 1) (hy : ∑ c : Λ, y c = N) : N ≤ Λ.card := by
  calc N = ∑ c : Λ, y c := hy.symm
    _ ≤ ∑ _c : Λ, (1 : ℕ) := Finset.sum_le_sum fun c _ ↦ hbin c
    _ = Λ.card := by simp

private theorem mul_div_succ_le (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (N : ℝ) * (η / ((N : ℝ) + 1)) ≤ η := by
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

private theorem exists_delta_finset {α β : Type*} (s : Finset α) {t : Set β}
    {P : α → β → ℝ → Prop}
    (hP : ∀ a ∈ s, ∃ δ > 0, ∀ b ∈ t, ∀ ε ∈ Icc (0 : ℝ) δ, P a b ε) :
    ∃ δ₀ > 0, ∀ a ∈ s, ∀ b ∈ t, ∀ ε ∈ Icc (0 : ℝ) δ₀, P a b ε := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun a ha ↦ False.elim (Finset.notMem_empty a ha)⟩
  choose δ hδpos hδP using fun a : {x // x ∈ s} ↦ hP a.1 a.2
  obtain ⟨a₀, _, ha₀min⟩ := s.attach.exists_min_image δ (Finset.attach_nonempty_iff.2 hne)
  refine ⟨δ a₀, hδpos a₀, fun a ha b hb ε hε ↦
    hδP ⟨a, ha⟩ b hb ε ⟨hε.1, hε.2.trans (ha₀min ⟨a, ha⟩ (Finset.mem_attach _ _))⟩⟩

private theorem tendsto_finset_sum' {α : Type*} (s : Finset α) {u : α → ℕ → ℝ} {l : α → ℝ}
    (hu : ∀ a ∈ s, Tendsto (u a) atTop (𝓝 (l a))) :
    Tendsto (fun j ↦ ∑ a ∈ s, u a j) atTop (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hu b (Finset.mem_insert_of_mem hb))

private theorem mapClusterPt_of_tendsto_subseq {X : Type*} [TopologicalSpace X] {u : ℕ → X}
    {a : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (ht : Tendsto (u ∘ φ) atTop (𝓝 a)) :
    MapClusterPt a atTop u := by
  have hcl : ClusterPt a (map (u ∘ φ) atTop) := ht.mapClusterPt
  rw [← Filter.map_map] at hcl
  exact hcl.mono (Filter.map_mono hφ.tendsto_atTop)

private theorem eventually_eq_of_tendsto_weights {Λ : Finset (EuclideanSpace ℝ (Fin n))}
    {y : ℕ → (Λ → ℕ)} {ybar : Λ → ℕ} (hy : Tendsto y atTop (𝓝 ybar)) :
    ∀ᶠ j in atTop, y j = ybar :=
  hy.eventually ((isOpen_discrete ({ybar} : Set (Λ → ℕ))).mem_nhds rfl)

private theorem eventually_mem_Icc_of_tendsto_zero {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hεpos : ∀ k, 0 < ε k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ε k ∈ Icc (0 : ℝ) δ := by
  filter_upwards [(Metric.tendsto_nhds.1 hε) δ hδ] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_pos (hεpos k)] at hk
  exact ⟨(hεpos k).le, hk.le⟩

private theorem mipLowerVal_le_mipLowerInterVal (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hg : IsControlFamily f A g) {ε : ℝ} (hε : 0 < ε)
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A) (hΛne : Λ.Nonempty ∨ N = 0)
    (hΓ : IsEpsNet A ε Γ) : mipLowerVal f g Λ Γ ε N ≤ mipLowerInterVal f A Λ N := by
  obtain ⟨⟨x, y⟩, hxy, hx⟩ := (isGreatest_mipLower hΛne (hΓ.nonempty hAne)).1
  rw [mem_mipLowerFeasible] at hxy; rw [← hx]
  exact (isGreatest_mipLowerInter hf hAne hΛne).2 ⟨(x, y),
    mem_mipLowerInterFeasible.2 ⟨hxy.1, lemma_lower_bound hg hε hΛ hΓ y x hxy.2⟩, rfl⟩

private theorem mipLowerBinaryVal_le_mipLowerInterBinaryVal (hf : IsRadialKernel f)
    (hAne : A.Nonempty) (hg : IsControlFamily f A g) {ε : ℝ} (hε : 0 < ε)
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A) (hN : N ≤ Λ.card)
    (hΓ : IsEpsNet A ε Γ) : mipLowerBinaryVal f g Λ Γ ε N ≤ mipLowerInterBinaryVal f A Λ N := by
  obtain ⟨⟨x, y⟩, hxy, hx⟩ := (isGreatest_mipLowerBinary hN (hΓ.nonempty hAne)).1
  rw [mem_mipLowerBinaryFeasible] at hxy; rw [← hx]
  exact (isGreatest_mipLowerInterBinary hf hAne hN).2 ⟨(x, y),
    mem_mipLowerInterBinaryFeasible.2 ⟨hxy.1, hxy.2.1, lemma_lower_bound hg hε hΛ hΓ y x hxy.2.2⟩,
    rfl⟩

private theorem mipLowerInterVal_le_maxPolarization (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) {Λ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A) (hΛne : Λ.Nonempty ∨ N = 0) :
    mipLowerInterVal f A Λ N ≤ maxPolarization f A N := by
  obtain ⟨⟨x, y⟩, hxy, hx⟩ := (isGreatest_mipLowerInter hf hAne hΛne).1
  rw [mem_mipLowerInterFeasible] at hxy; rw [← hx]
  have hmem := mem_multisetConfig.1 (configOfWeights_mem_multisetConfig hxy.1)
  exact (isGreatest_sip hf hAne hAcpt N).2 ⟨(x, configOfWeights Λ y),
    mem_sipFeasible.2 ⟨mem_multisetConfig.2 ⟨hmem.1, fun c hc ↦ hΛ (hmem.2 c hc)⟩,
      fun p hp ↦ by rw [potential_configOfWeights]; exact hxy.2 p hp⟩, rfl⟩

private theorem maxPolarization_le_mipUpperInterVal (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) {Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A) (hΓne : Γ.Nonempty) (N : ℕ) :
    maxPolarization f A N ≤ mipUpperInterVal f A Γ N := by
  obtain ⟨⟨x, C⟩, hC, hx⟩ := (isGreatest_sip hf hAne hAcpt N).1
  rw [mem_sipFeasible] at hC; rw [← hx]
  exact (isGreatest_mipUpperInter hf hAne hAcpt hΓne N).2
    ⟨(x, C), mem_mipUpperInterFeasible.2 ⟨hC.1, fun p hp ↦ hC.2 p (hΓ hp)⟩, rfl⟩

private theorem mipUpperInterVal_le_mipUpperVal (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) (hg : IsControlFamily f A g) {ε : ℝ} (hε : 0 < ε)
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} (hΛ : IsEpsNet (convexHull ℝ A) ε Λ)
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A) (hΓne : Γ.Nonempty) (N : ℕ) :
    mipUpperInterVal f A Γ N ≤ mipUpperVal f g Λ Γ ε N := by
  have hΛne : Λ.Nonempty := hΛ.nonempty (hAne.mono (subset_convexHull ℝ A))
  obtain ⟨⟨x, C⟩, hC, hx⟩ := (isGreatest_mipUpperInter hf hAne hAcpt hΓne N).1
  rw [mem_mipUpperInterFeasible] at hC; rw [← hx]
  obtain ⟨y, hy_sum, hy_bd⟩ := lemma_upper_bound_weights hg hε hΛ hΓ hC.1 x hC.2
  exact (isGreatest_mipUpper (Or.inl hΛne) hΓne).2
    ⟨(x, y), mem_mipUpperFeasible.2 ⟨hy_sum, hy_bd⟩, rfl⟩

private theorem mipLowerBinaryVal_zero {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hΓne : Γ.Nonempty) : mipLowerBinaryVal f g Λ Γ ε 0 = 0 := by
  have hmax := isGreatest_mipLowerBinary (f := f) (g := g) (Λ := Λ) (Γ := Γ) (εΓ := ε)
    (Nat.zero_le Λ.card) hΓne
  refine le_antisymm ?_ (hmax.2 ⟨(0, fun _ ↦ 0),
    mem_mipLowerBinaryFeasible.2 ⟨fun _ ↦ Nat.zero_le 1, by simp, fun _ _ ↦ by simp⟩, rfl⟩)
  obtain ⟨⟨x, y⟩, hxy, hx⟩ := hmax.1; rw [mem_mipLowerBinaryFeasible] at hxy; rw [← hx]
  have hy0 : ∀ c : Λ, y c = 0 := fun c ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)).trans_eq hxy.2.1)
  obtain ⟨p, hp⟩ := hΓne; simpa [hy0] using hxy.2.2 p hp

private theorem mipUpperBinaryVal_zero {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hΓne : Γ.Nonempty) : mipUpperBinaryVal f g Λ Γ ε 0 = 0 := by
  have hmax := isGreatest_mipUpperBinary (f := f) (g := g) (Λ := Λ) (Γ := Γ) (εΛ := ε)
    (Nat.zero_le Λ.card) hΓne
  refine le_antisymm ?_ (hmax.2 ⟨(0, fun _ ↦ 0),
    mem_mipUpperBinaryFeasible.2 ⟨fun _ ↦ Nat.zero_le 1, by simp, fun _ _ ↦ by simp⟩, rfl⟩)
  obtain ⟨⟨x, y⟩, hxy, hx⟩ := hmax.1; rw [mem_mipUpperBinaryFeasible] at hxy; rw [← hx]
  have hy0 : ∀ c : Λ, y c = 0 := fun c ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)).trans_eq hxy.2.1)
  obtain ⟨p, hp⟩ := hΓne; simpa [hy0] using hxy.2.2 p hp

private theorem mipUpperInterVal_zero (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) {Γ : Finset (EuclideanSpace ℝ (Fin n))} (hΓne : Γ.Nonempty) :
    mipUpperInterVal f A Γ 0 = 0 := by
  have hmax := isGreatest_mipUpperInter hf hAne hAcpt hΓne 0
  refine le_antisymm ?_ (hmax.2 ⟨(0, 0), mem_mipUpperInterFeasible.2
    ⟨mem_multisetConfig.2 ⟨by simp, fun c hc ↦ False.elim (Multiset.notMem_zero c hc)⟩,
      fun _ _ ↦ by simp⟩, rfl⟩)
  obtain ⟨⟨x, C⟩, hC, hx⟩ := hmax.1; rw [mem_mipUpperInterFeasible] at hC; rw [← hx]
  have hC0 : C = 0 := Multiset.card_eq_zero.1 (mem_multisetConfig.1 hC.1).1
  obtain ⟨p, hp⟩ := hΓne
  have h := hC.2 p hp; rwa [hC0, potential_zero] at h

private theorem maxPolarization_zero (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) : maxPolarization f A 0 = 0 := by
  have hmax := isGreatest_sip hf hAne hAcpt 0
  refine le_antisymm ?_ (hmax.2 ⟨(0, 0), mem_sipFeasible.2
    ⟨mem_multisetConfig.2 ⟨by simp, fun c hc ↦ False.elim (Multiset.notMem_zero c hc)⟩,
      fun _ _ ↦ by simp⟩, rfl⟩)
  obtain ⟨⟨x, C⟩, hC, hx⟩ := hmax.1; rw [mem_sipFeasible] at hC; rw [← hx]
  have hC0 : C = 0 := Multiset.card_eq_zero.1 (mem_multisetConfig.1 hC.1).1
  obtain ⟨p, hp⟩ := hAne
  have h := hC.2 p hp; rwa [hC0, potential_zero] at h

private theorem exists_inj_near_of_isOrderEpsNet {S : Set (EuclideanSpace ℝ (Fin n))}
    {ε : ℝ} {N : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin n))} (hΛ : IsOrderEpsNet S ε N Λ)
    (ω : Fin N → EuclideanSpace ℝ (Fin n)) (hω : ∀ i, ω i ∈ S) :
    ∃ ω' : Fin N → EuclideanSpace ℝ (Fin n),
      Function.Injective ω' ∧ ∀ i, ω' i ∈ Λ ∧ dist (ω' i) (ω i) < ε := by
  classical
  have hrec : ∀ k (hk : k ≤ N),
      ∃ φ : Fin k → EuclideanSpace ℝ (Fin n),
        Function.Injective φ ∧
        ∀ i : Fin k, φ i ∈ Λ ∧ dist (φ i) (ω ⟨i.1, lt_of_lt_of_le i.2 hk⟩) < ε := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨φ, hφinj, hφprop⟩ := ih (Nat.le_of_succ_le hk)
      let used := Finset.univ.image φ
      let B := Λ.filter fun c ↦ dist c (ω ⟨k, hk⟩) < ε
      have hnot_sub : ¬ B ⊆ used := fun hsub ↦ by
        have h1 := ((isOrderEpsNet_iff.1 hΛ).2 (ω ⟨k, hk⟩) (hω ⟨k, hk⟩)).trans
          (Finset.card_le_card hsub)
        have h2 : used.card ≤ k := (Finset.card_image_le (s := Finset.univ)).trans (by simp)
        omega
      obtain ⟨z, hzB, hznot⟩ := Finset.not_subset.1 hnot_sub
      obtain ⟨hzΛ, hzdist⟩ := Finset.mem_filter.1 hzB
      let φ' : Fin (k + 1) → EuclideanSpace ℝ (Fin n) :=
        fun i ↦ if hi : i.1 < k then φ ⟨i.1, hi⟩ else z
      refine ⟨φ', fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [φ'] at hij
        split_ifs at hij with hi hj hj
        · exact Fin.ext (Fin.mk.inj (hφinj hij))
        · exact False.elim (hznot (Finset.mem_image.2 ⟨⟨i.1, hi⟩, Finset.mem_univ _, hij⟩))
        · exact False.elim (hznot (Finset.mem_image.2 ⟨⟨j.1, hj⟩, Finset.mem_univ _, hij.symm⟩))
        · exact Fin.ext (by omega)
      · dsimp only [φ']
        split_ifs with hi
        · exact hφprop ⟨i.1, hi⟩
        · have hfin : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin N) = ⟨k, hk⟩ :=
            Fin.ext (show i.1 = k by have := i.isLt; omega)
          rw [hfin]; exact ⟨hzΛ, hzdist⟩
  exact hrec N le_rfl

private theorem lower_constraint_limit (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hg : IsControlFamily f A g) {Λ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (hΓ : ∀ k, IsEpsNet A (ε k) (Γ k))
    {x : ℕ → ℝ} {y : ℕ → (Λ → ℕ)}
    (hcon : ∀ k, ∀ p ∈ Γ k, x k ≤ ∑ c : Λ, (y k c : ℝ) * (f (dist c.1 p) - g c.1 p (ε k)))
    {φ : ℕ → ℕ} (hφmono : StrictMono φ) {xbar : ℝ} {ybar : Λ → ℕ}
    (hxφ : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xbar)) (hyφ : ∀ᶠ j in atTop, y (φ j) = ybar) :
    ∀ p ∈ A, xbar ≤ ∑ c : Λ, (ybar c : ℝ) * f (dist c.1 p) := by
  have hεφ : Tendsto (fun j ↦ ε (φ j)) atTop (𝓝 0) := hε.comp hφmono.tendsto_atTop
  have hεpos : ∀ k, 0 < ε k := fun k ↦ (hΓ k).pos_of_nonempty hAne
  intro p hpA
  choose p' hp'Γ hp'dist using fun k ↦ (hΓ k).2 p hpA
  have hp'tend : Tendsto (fun j ↦ p' (φ j)) atTop (𝓝 p) := by
    rw [Metric.tendsto_nhds]; intro r hr
    filter_upwards [(Metric.tendsto_nhds.1 hεφ) r hr] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (hεpos (φ j))] at hj
    rw [dist_comm]; exact (hp'dist (φ j)).trans hj
  have hsum_tend : Tendsto (fun j ↦ ∑ c : Λ, (ybar c : ℝ) * f (dist c.1 (p' (φ j))))
      atTop (𝓝 (∑ c : Λ, (ybar c : ℝ) * f (dist c.1 p))) := by
    refine tendsto_finset_sum' Finset.univ fun c _ ↦ tendsto_const_nhds.mul ?_
    have hdist_tend : Tendsto (fun j ↦ dist c.1 (p' (φ j))) atTop (𝓝 (dist c.1 p)) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp hp'tend
    exact (hf.continuousOn.continuousWithinAt (mem_Ici.mpr dist_nonneg)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdist_tend
        (.of_forall fun _ ↦ mem_Ici.mpr dist_nonneg))
  have hle_ev : ∀ᶠ j in atTop, x (φ j) ≤ ∑ c : Λ, (ybar c : ℝ) * f (dist c.1 (p' (φ j))) := by
    filter_upwards [hyφ] with j hj
    have h1 := hcon (φ j) (p' (φ j)) (hp'Γ (φ j))
    rw [hj] at h1
    refine h1.trans (Finset.sum_le_sum fun c _ ↦ ?_)
    have hgnn := hg.nonneg (hΛ c.2) ((hΓ (φ j)).1 (hp'Γ (φ j))) (hεpos (φ j)).le
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  exact le_of_tendsto_of_tendsto hxφ hsum_tend hle_ev

private theorem lower_shift_feasible {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A) {x₀ : ℝ} {y₀ : Λ → ℕ}
    (hy₀ : ∑ c : Λ, y₀ c = N) (hx₀ : ∀ p ∈ A, x₀ ≤ ∑ c : Λ, (y₀ c : ℝ) * f (dist c.1 p))
    {ε η : ℝ} (hη : 0 ≤ η) (hgbd : ∀ c ∈ Λ, ∀ p ∈ A, g c p ε ≤ η / ((N : ℝ) + 1)) :
    ∀ p ∈ Γ, x₀ - η ≤ ∑ c : Λ, (y₀ c : ℝ) * (f (dist c.1 p) - g c.1 p ε) := by
  intro p hpΓ
  have hpA : p ∈ A := hΓ hpΓ
  have hsum_g : ∑ c : Λ, (y₀ c : ℝ) * g c.1 p ε ≤ η := by
    calc ∑ c : Λ, (y₀ c : ℝ) * g c.1 p ε
        ≤ ∑ c : Λ, (y₀ c : ℝ) * (η / ((N : ℝ) + 1)) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hgbd c.1 c.2 p hpA)
            (Nat.cast_nonneg _)
      _ = (∑ c : Λ, (y₀ c : ℝ)) * (η / ((N : ℝ) + 1)) := (Finset.sum_mul _ _ _).symm
      _ = (N : ℝ) * (η / ((N : ℝ) + 1)) := by norm_cast; rw [hy₀]
      _ ≤ η := mul_div_succ_le N hη
  have hsplit : ∑ c : Λ, (y₀ c : ℝ) * (f (dist c.1 p) - g c.1 p ε) =
      (∑ c : Λ, (y₀ c : ℝ) * f (dist c.1 p)) - ∑ c : Λ, (y₀ c : ℝ) * g c.1 p ε := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit]; linarith [hx₀ p hpA]

private theorem upper_shift_feasible {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A) {x₀ : ℝ} {y₀ : Λ → ℕ}
    (hy₀ : ∑ c : Λ, y₀ c = N) {ε η : ℝ} (hη : 0 ≤ η)
    (hx₀ : ∀ p ∈ Γ, x₀ ≤ ∑ c : Λ, (y₀ c : ℝ) * (f (dist c.1 p) + g c.1 p ε))
    (hgbd : ∀ p ∈ Γ, ∀ c ∈ convexHull ℝ A, g c p ε ≤ η / ((N : ℝ) + 1)) :
    ∀ p ∈ Γ, x₀ - η ≤ potential f p (configOfWeights Λ y₀) := by
  intro p hpΓ
  rw [potential_configOfWeights]
  have hsum_g : ∑ c : Λ, (y₀ c : ℝ) * g c.1 p ε ≤ η := by
    calc ∑ c : Λ, (y₀ c : ℝ) * g c.1 p ε
        ≤ ∑ c : Λ, (y₀ c : ℝ) * (η / ((N : ℝ) + 1)) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hgbd p hpΓ c.1 (hΛ c.2))
            (Nat.cast_nonneg _)
      _ = (∑ c : Λ, (y₀ c : ℝ)) * (η / ((N : ℝ) + 1)) := (Finset.sum_mul _ _ _).symm
      _ = (N : ℝ) * (η / ((N : ℝ) + 1)) := by norm_cast; rw [hy₀]
      _ ≤ η := mul_div_succ_le N hη
  have hsplit : ∑ c : Λ, (y₀ c : ℝ) * (f (dist c.1 p) + g c.1 p ε) =
      (∑ c : Λ, (y₀ c : ℝ) * f (dist c.1 p)) + ∑ c : Λ, (y₀ c : ℝ) * g c.1 p ε := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  linarith [hx₀ p hpΓ]

end Helpers

section LowerConvergence

/-- Lower-bound MIP convergence: under uniform vanishing of $p \mapsto g_{c, p}$ at $0$ for each
$c \in \Lambda$, any accumulation point $(\bar x, \bar y)$ of optimal solutions of the lower-bound
MIPs as $\varepsilon_k \to 0$ is an optimal solution of the intermediate lower-bound program. -/
theorem thm_lower_convergence (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hg : IsControlFamily f A g) {Λ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A)
    (hunif : ∀ c ∈ Λ, UniformControlAtZeroInP A c g) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (hΓ : ∀ k, IsEpsNet A (ε k) (Γ k))
    {N : ℕ} {x : ℕ → ℝ} {y : ℕ → (Λ → ℕ)}
    (hfeas : ∀ k, (x k, y k) ∈ mipLowerFeasible f g Λ (Γ k) (ε k) N)
    (hopt : ∀ k, x k = mipLowerVal f g Λ (Γ k) (ε k) N) {xbar : ℝ} {ybar : Λ → ℕ}
    (hacc : MapClusterPt (xbar, ybar) atTop (fun k ↦ (x k, y k))) :
    (xbar, ybar) ∈ mipLowerInterFeasible f A Λ N ∧ xbar = mipLowerInterVal f A Λ N := by
  obtain ⟨φ, hφmono, hφtend⟩ := hacc.tendsto_subseq
  have hxφ : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xbar) :=
    continuous_fst.continuousAt.tendsto.comp hφtend
  have hyφ : ∀ᶠ j in atTop, y (φ j) = ybar :=
    eventually_eq_of_tendsto_weights (continuous_snd.continuousAt.tendsto.comp hφtend)
  have hεφ : Tendsto (fun j ↦ ε (φ j)) atTop (𝓝 0) := hε.comp hφmono.tendsto_atTop
  have hεpos : ∀ k, 0 < ε k := fun k ↦ (hΓ k).pos_of_nonempty hAne
  have hsum_ybar : ∑ c : Λ, ybar c = N := by
    obtain ⟨j, hj⟩ := hyφ.exists; rw [← hj]; exact (mem_mipLowerFeasible.1 (hfeas (φ j))).1
  have hΛne : Λ.Nonempty ∨ N = 0 := nonempty_or_zero_of_sum_eq hsum_ybar
  have hfeas_bar : (xbar, ybar) ∈ mipLowerInterFeasible f A Λ N := mem_mipLowerInterFeasible.2
    ⟨hsum_ybar, lower_constraint_limit hf hAne hg hΛ hε hΓ
      (fun k ↦ (mem_mipLowerFeasible.1 (hfeas k)).2) hφmono hxφ hyφ⟩
  refine ⟨hfeas_bar, le_antisymm
    ((isGreatest_mipLowerInter hf hAne hΛne).2 (mem_image_of_mem _ hfeas_bar)) ?_⟩
  obtain ⟨⟨x₀, y₀⟩, hxy₀, hx₀eq⟩ := (isGreatest_mipLowerInter hf hAne hΛne).1
  rw [mem_mipLowerInterFeasible] at hxy₀; rw [← hx₀eq]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := exists_delta_finset Λ fun c hc ↦
    hunif c hc (η / ((N : ℝ) + 1)) (by positivity)
  have hle_ev : ∀ᶠ j in atTop, x₀ - η ≤ x (φ j) := by
    filter_upwards [eventually_mem_Icc_of_tendsto_zero hεφ (fun j ↦ hεpos (φ j)) hδ₀pos] with j hj
    rw [hopt (φ j)]
    have hshift : (x₀ - η, y₀) ∈ mipLowerFeasible f g Λ (Γ (φ j)) (ε (φ j)) N :=
      mem_mipLowerFeasible.2 ⟨hxy₀.1, lower_shift_feasible (hΓ (φ j)).1 hxy₀.1 hxy₀.2 hη.le
        fun c hc p hp ↦ hδ₀ c hc p hp (ε (φ j)) hj⟩
    exact (isGreatest_mipLower hΛne ((hΓ (φ j)).nonempty hAne)).2 (mem_image_of_mem _ hshift)
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hxφ hle_ev]

/-- Optimal-value convergence for the lower-bound MIPs to the intermediate lower-bound value as
$\varepsilon_k \to 0$. -/
theorem tendsto_mipLowerVal (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hg : IsControlFamily f A g) {Λ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A)
    {N : ℕ} (hΛne : Λ.Nonempty ∨ N = 0) (hunif : ∀ c ∈ Λ, UniformControlAtZeroInP A c g)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (hΓ : ∀ k, IsEpsNet A (ε k) (Γ k)) :
    Tendsto (fun k ↦ mipLowerVal f g Λ (Γ k) (ε k) N) atTop (𝓝 (mipLowerInterVal f A Λ N)) := by
  have hεpos : ∀ k, 0 < ε k := fun k ↦ (hΓ k).pos_of_nonempty hAne
  obtain ⟨⟨x₀, y₀⟩, hxy₀, hx₀eq⟩ := (isGreatest_mipLowerInter hf hAne hΛne).1
  rw [mem_mipLowerInterFeasible] at hxy₀
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := exists_delta_finset Λ fun c hc ↦
    hunif c hc ((η / 2) / ((N : ℝ) + 1)) (by positivity)
  filter_upwards [eventually_mem_Icc_of_tendsto_zero hε hεpos hδ₀pos] with k hk
  have hupper := mipLowerVal_le_mipLowerInterVal hf hAne hg (hεpos k) hΛ hΛne (hΓ k)
  have hshift : (x₀ - η / 2, y₀) ∈ mipLowerFeasible f g Λ (Γ k) (ε k) N :=
    mem_mipLowerFeasible.2 ⟨hxy₀.1, lower_shift_feasible (hΓ k).1 hxy₀.1 hxy₀.2 (half_pos hη).le
      fun c hc p hp ↦ hδ₀ c hc p hp (ε k) hk⟩
  have hlower : mipLowerInterVal f A Λ N - η / 2 ≤ mipLowerVal f g Λ (Γ k) (ε k) N := by
    rw [← hx₀eq]
    exact (isGreatest_mipLower hΛne ((hΓ k).nonempty hAne)).2 (mem_image_of_mem _ hshift)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Existence of an accumulation point for any sequence of optimal solutions of the lower-bound
MIPs as $\varepsilon_k \to 0$. -/
theorem exists_mapClusterPt_mipLower (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hg : IsControlFamily f A g) {Λ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A)
    (hunif : ∀ c ∈ Λ, UniformControlAtZeroInP A c g) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (hΓ : ∀ k, IsEpsNet A (ε k) (Γ k))
    {N : ℕ} {x : ℕ → ℝ} {y : ℕ → (Λ → ℕ)}
    (hfeas : ∀ k, (x k, y k) ∈ mipLowerFeasible f g Λ (Γ k) (ε k) N)
    (hopt : ∀ k, x k = mipLowerVal f g Λ (Γ k) (ε k) N) :
    ∃ (xbar : ℝ) (ybar : Λ → ℕ), MapClusterPt (xbar, ybar) atTop (fun k ↦ (x k, y k)) := by
  have hΛne := nonempty_or_zero_of_sum_eq (mem_mipLowerFeasible.1 (hfeas 0)).1
  have hx_tend : Tendsto x atTop (𝓝 (mipLowerInterVal f A Λ N)) := by
    rw [show x = fun k ↦ mipLowerVal f g Λ (Γ k) (ε k) N from funext hopt]
    exact tendsto_mipLowerVal hf hAne hg hΛ hΛne hunif hε hΓ
  obtain ⟨ybar, _, φ, hφmono, hyφ⟩ := (finite_weights_sum_eq Λ N).isCompact.tendsto_subseq
    fun k ↦ (mem_mipLowerFeasible.1 (hfeas k)).1
  exact ⟨mipLowerInterVal f A Λ N, ybar,
    mapClusterPt_of_tendsto_subseq hφmono ((hx_tend.comp hφmono.tendsto_atTop).prodMk_nhds hyφ)⟩

/-- Binary-variable analogue of `thm_lower_convergence`: any accumulation point of binary-weight
optimal solutions of the lower-bound MIPs is optimal for the binary intermediate lower-bound
program. -/
theorem thm_lower_convergence_binary (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hg : IsControlFamily f A g) {Λ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A)
    (hunif : ∀ c ∈ Λ, UniformControlAtZeroInP A c g) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (hΓ : ∀ k, IsEpsNet A (ε k) (Γ k))
    {N : ℕ} {x : ℕ → ℝ} {y : ℕ → (Λ → ℕ)}
    (hfeas : ∀ k, (x k, y k) ∈ mipLowerBinaryFeasible f g Λ (Γ k) (ε k) N)
    (hopt : ∀ k, x k = mipLowerBinaryVal f g Λ (Γ k) (ε k) N) {xbar : ℝ} {ybar : Λ → ℕ}
    (hacc : MapClusterPt (xbar, ybar) atTop (fun k ↦ (x k, y k))) :
    (xbar, ybar) ∈ mipLowerInterBinaryFeasible f A Λ N ∧
      xbar = mipLowerInterBinaryVal f A Λ N := by
  obtain ⟨φ, hφmono, hφtend⟩ := hacc.tendsto_subseq
  have hxφ : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xbar) :=
    continuous_fst.continuousAt.tendsto.comp hφtend
  have hyφ : ∀ᶠ j in atTop, y (φ j) = ybar :=
    eventually_eq_of_tendsto_weights (continuous_snd.continuousAt.tendsto.comp hφtend)
  have hεφ : Tendsto (fun j ↦ ε (φ j)) atTop (𝓝 0) := hε.comp hφmono.tendsto_atTop
  have hεpos : ∀ k, 0 < ε k := fun k ↦ (hΓ k).pos_of_nonempty hAne
  have hybar_props : (∀ c : Λ, ybar c ≤ 1) ∧ ∑ c : Λ, ybar c = N := by
    obtain ⟨j, hj⟩ := hyφ.exists; rw [← hj]
    have h := mem_mipLowerBinaryFeasible.1 (hfeas (φ j)); exact ⟨h.1, h.2.1⟩
  have hN : N ≤ Λ.card := le_card_of_binary_sum_eq hybar_props.1 hybar_props.2
  have hfeas_bar : (xbar, ybar) ∈ mipLowerInterBinaryFeasible f A Λ N :=
    mem_mipLowerInterBinaryFeasible.2 ⟨hybar_props.1, hybar_props.2,
      lower_constraint_limit hf hAne hg hΛ hε hΓ
        (fun k ↦ (mem_mipLowerBinaryFeasible.1 (hfeas k)).2.2) hφmono hxφ hyφ⟩
  refine ⟨hfeas_bar, le_antisymm
    ((isGreatest_mipLowerInterBinary hf hAne hN).2 (mem_image_of_mem _ hfeas_bar)) ?_⟩
  obtain ⟨⟨x₀, y₀⟩, hxy₀, hx₀eq⟩ := (isGreatest_mipLowerInterBinary hf hAne hN).1
  rw [mem_mipLowerInterBinaryFeasible] at hxy₀; rw [← hx₀eq]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := exists_delta_finset Λ fun c hc ↦
    hunif c hc (η / ((N : ℝ) + 1)) (by positivity)
  have hle_ev : ∀ᶠ j in atTop, x₀ - η ≤ x (φ j) := by
    filter_upwards [eventually_mem_Icc_of_tendsto_zero hεφ (fun j ↦ hεpos (φ j)) hδ₀pos] with j hj
    rw [hopt (φ j)]
    have hshift : (x₀ - η, y₀) ∈ mipLowerBinaryFeasible f g Λ (Γ (φ j)) (ε (φ j)) N :=
      mem_mipLowerBinaryFeasible.2 ⟨hxy₀.1, hxy₀.2.1, lower_shift_feasible (hΓ (φ j)).1
        hxy₀.2.1 hxy₀.2.2 hη.le fun c hc p hp ↦ hδ₀ c hc p hp (ε (φ j)) hj⟩
    exact (isGreatest_mipLowerBinary hN ((hΓ (φ j)).nonempty hAne)).2 (mem_image_of_mem _ hshift)
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hxφ hle_ev]

/-- Optimal-value convergence for the binary lower-bound MIPs to the binary intermediate
lower-bound value as $\varepsilon_k \to 0$. -/
theorem tendsto_mipLowerBinaryVal (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hg : IsControlFamily f A g) {Λ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A) {N : ℕ} (hN : N ≤ Λ.card)
    (hunif : ∀ c ∈ Λ, UniformControlAtZeroInP A c g) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (hΓ : ∀ k, IsEpsNet A (ε k) (Γ k)) :
    Tendsto (fun k ↦ mipLowerBinaryVal f g Λ (Γ k) (ε k) N) atTop
      (𝓝 (mipLowerInterBinaryVal f A Λ N)) := by
  have hεpos : ∀ k, 0 < ε k := fun k ↦ (hΓ k).pos_of_nonempty hAne
  obtain ⟨⟨x₀, y₀⟩, hxy₀, hx₀eq⟩ := (isGreatest_mipLowerInterBinary hf hAne hN).1
  rw [mem_mipLowerInterBinaryFeasible] at hxy₀
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := exists_delta_finset Λ fun c hc ↦
    hunif c hc ((η / 2) / ((N : ℝ) + 1)) (by positivity)
  filter_upwards [eventually_mem_Icc_of_tendsto_zero hε hεpos hδ₀pos] with k hk
  have hupper := mipLowerBinaryVal_le_mipLowerInterBinaryVal hf hAne hg (hεpos k) hΛ hN (hΓ k)
  have hshift : (x₀ - η / 2, y₀) ∈ mipLowerBinaryFeasible f g Λ (Γ k) (ε k) N :=
    mem_mipLowerBinaryFeasible.2 ⟨hxy₀.1, hxy₀.2.1, lower_shift_feasible (hΓ k).1 hxy₀.2.1 hxy₀.2.2
      (half_pos hη).le fun c hc p hp ↦ hδ₀ c hc p hp (ε k) hk⟩
  have hlower : mipLowerInterBinaryVal f A Λ N - η / 2 ≤ mipLowerBinaryVal f g Λ (Γ k) (ε k) N := by
    rw [← hx₀eq]
    exact (isGreatest_mipLowerBinary hN ((hΓ k).nonempty hAne)).2 (mem_image_of_mem _ hshift)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Corollary of `thm_lower_convergence` for the canonical local control family
`canonicalControl f` on compact nonempty $A$. -/
theorem thm_lower_convergence_canonicalControl (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) {Λ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (hΓ : ∀ k, IsEpsNet A (ε k) (Γ k))
    {N : ℕ} {x : ℕ → ℝ} {y : ℕ → (Λ → ℕ)}
    (hfeas : ∀ k, (x k, y k) ∈ mipLowerFeasible f (canonicalControl f) Λ (Γ k) (ε k) N)
    (hopt : ∀ k, x k = mipLowerVal f (canonicalControl f) Λ (Γ k) (ε k) N) {xbar : ℝ}
    {ybar : Λ → ℕ} (hacc : MapClusterPt (xbar, ybar) atTop (fun k ↦ (x k, y k))) :
    (xbar, ybar) ∈ mipLowerInterFeasible f A Λ N ∧ xbar = mipLowerInterVal f A Λ N :=
  thm_lower_convergence hf hAne (isControlFamily_canonicalControl hf.continuousOn hf.antitoneOn A)
    hΛ (fun _ hc ↦ (uniformControlAtZero_canonicalControl hf.continuousOn hf.antitoneOn hAne
      hAcpt).inP (hΛ hc)) hε hΓ hfeas hopt hacc

/-- Corollary of `thm_lower_convergence` for global Lipschitz control families
$g_{c, p}(\varepsilon) = L \varepsilon$. -/
theorem thm_lower_convergence_lipschitz (hf : IsRadialKernel f) (hAne : A.Nonempty)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ s ≥ 0, ∀ t ≥ 0, |f s - f t| ≤ L * |s - t|)
    {Λ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (hΓ : ∀ k, IsEpsNet A (ε k) (Γ k))
    {N : ℕ} {x : ℕ → ℝ} {y : ℕ → (Λ → ℕ)}
    (hfeas : ∀ k, (x k, y k) ∈ mipLowerFeasible f (fun _ _ e ↦ L * e) Λ (Γ k) (ε k) N)
    (hopt : ∀ k, x k = mipLowerVal f (fun _ _ e ↦ L * e) Λ (Γ k) (ε k) N) {xbar : ℝ}
    {ybar : Λ → ℕ} (hacc : MapClusterPt (xbar, ybar) atTop (fun k ↦ (x k, y k))) :
    (xbar, ybar) ∈ mipLowerInterFeasible f A Λ N ∧ xbar = mipLowerInterVal f A Λ N :=
  thm_lower_convergence hf hAne (isControlFamily_lipschitz A hL hlip) hΛ
    (fun _ hc ↦ (uniformControlAtZero_lipschitz A hL).inP (hΛ hc)) hε hΓ hfeas hopt hacc

end LowerConvergence

section UpperConvergence

private theorem upper_accum_feasible (hf : IsRadialKernel f) (hAcpt : IsCompact A)
    {Γ : Finset (EuclideanSpace ℝ (Fin n))} (hunif : ∀ p ∈ Γ, UniformControlAtZeroInC A p g)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hεpos : ∀ k, 0 < ε k)
    {Λ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛsub : ∀ k, (Λ k : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A)
    {N : ℕ} {x : ℕ → ℝ} {y : ∀ k, Λ k → ℕ} {ω : ℕ → (Fin N → EuclideanSpace ℝ (Fin n))}
    (hysum : ∀ k, ∑ c : Λ k, y k c = N)
    (hcon : ∀ k, ∀ p ∈ Γ, x k ≤ ∑ c : Λ k, (y k c : ℝ) * (f (dist c.1 p) + g c.1 p (ε k)))
    (hω : ∀ k, multisetOfFn (ω k) = configOfWeights (Λ k) (y k))
    {φ : ℕ → ℕ} (hφmono : StrictMono φ) {xbar : ℝ} {ωbar : Fin N → EuclideanSpace ℝ (Fin n)}
    (hxφ : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xbar))
    (hωφ : Tendsto (fun j ↦ ω (φ j)) atTop (𝓝 ωbar)) :
    (xbar, multisetOfFn ωbar) ∈ mipUpperInterFeasible f A Γ N := by
  have hεφ : Tendsto (fun j ↦ ε (φ j)) atTop (𝓝 0) := hε.comp hφmono.tendsto_atTop
  have hAcpt_conv : IsCompact (convexHull ℝ A) := hAcpt.convexHull
  have hωmem : ∀ k i, ω k i ∈ convexHull ℝ A := fun k i ↦ by
    have hmem : ω k i ∈ configOfWeights (Λ k) (y k) := by
      rw [← hω k]; exact mem_multisetOfFn.2 ⟨i, rfl⟩
    obtain ⟨c, _, hceq⟩ := mem_configOfWeights.1 hmem
    rw [← hceq]; exact hΛsub k c.2
  have hωbar_mem : ∀ i : Fin N, ωbar i ∈ convexHull ℝ A := fun i ↦
    hAcpt_conv.isClosed.mem_of_tendsto ((tendsto_pi_nhds.1 hωφ) i)
      (.of_forall fun j ↦ hωmem (φ j) i)
  refine mem_mipUpperInterFeasible.2 ⟨multisetOfFn_mem_multisetConfig hωbar_mem, fun p hpΓ ↦ ?_⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨δ, hδpos, hδ⟩ := hunif p hpΓ (η / ((N : ℝ) + 1)) (by positivity)
  have hpot_tend : Tendsto (fun j ↦ potential f p (multisetOfFn (ω (φ j))) + η)
      atTop (𝓝 (potential f p (multisetOfFn ωbar) + η)) := by
    simp_rw [potential_ofFn]
    refine (tendsto_finset_sum' Finset.univ fun i _ ↦ ?_).add tendsto_const_nhds
    have hdist_tend : Tendsto (fun j ↦ dist p (ω (φ j) i)) atTop (𝓝 (dist p (ωbar i))) :=
      tendsto_const_nhds.dist ((tendsto_pi_nhds.1 hωφ) i)
    exact (hf.continuousOn.continuousWithinAt (mem_Ici.mpr dist_nonneg)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdist_tend
        (.of_forall fun _ ↦ mem_Ici.mpr dist_nonneg))
  have hle_ev : ∀ᶠ j in atTop, x (φ j) ≤ potential f p (multisetOfFn (ω (φ j))) + η := by
    filter_upwards [eventually_mem_Icc_of_tendsto_zero hεφ (fun j ↦ hεpos (φ j)) hδpos] with j hj
    have hsum_g : ∑ c : Λ (φ j), (y (φ j) c : ℝ) * g c.1 p (ε (φ j)) ≤ η := by
      calc ∑ c : Λ (φ j), (y (φ j) c : ℝ) * g c.1 p (ε (φ j))
          ≤ ∑ c : Λ (φ j), (y (φ j) c : ℝ) * (η / ((N : ℝ) + 1)) :=
            Finset.sum_le_sum fun c _ ↦
              mul_le_mul_of_nonneg_left (hδ c.1 (hΛsub (φ j) c.2) (ε (φ j)) hj) (Nat.cast_nonneg _)
        _ = (∑ c : Λ (φ j), (y (φ j) c : ℝ)) * (η / ((N : ℝ) + 1)) := (Finset.sum_mul _ _ _).symm
        _ = (N : ℝ) * (η / ((N : ℝ) + 1)) := by norm_cast; rw [hysum (φ j)]
        _ ≤ η := mul_div_succ_le N hη.le
    have hsplit : ∑ c : Λ (φ j), (y (φ j) c : ℝ) * (f (dist c.1 p) + g c.1 p (ε (φ j))) =
        potential f p (multisetOfFn (ω (φ j))) +
          ∑ c : Λ (φ j), (y (φ j) c : ℝ) * g c.1 p (ε (φ j)) := by
      rw [hω (φ j), potential_configOfWeights]; simp_rw [mul_add, Finset.sum_add_distrib]
    linarith [hcon (φ j) p hpΓ]
  exact le_of_tendsto_of_tendsto hxφ hpot_tend hle_ev

/-- Upper-bound MIP convergence: under uniform vanishing of $c \mapsto g_{c, p}$ at $0$ for each
$p \in \Gamma$, any accumulation point $(\bar x, \bar \omega)$ (in tuple representation) of optimal
solutions of the upper-bound MIPs as $\varepsilon_k \to 0$ yields an optimal solution
$(\bar x, \mathrm{multisetOfFn}(\bar \omega))$ of the intermediate upper-bound program. -/
theorem thm_upper_convergence (hf : IsRadialKernel f) (hAne : A.Nonempty) (hAcpt : IsCompact A)
    (hg : IsControlFamily f A g) {Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A) (hΓne : Γ.Nonempty)
    (hunif : ∀ p ∈ Γ, UniformControlAtZeroInC A p g) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Λ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (ε k) (Λ k))
    {N : ℕ} {x : ℕ → ℝ} {y : ∀ k, Λ k → ℕ} {ω : ℕ → (Fin N → EuclideanSpace ℝ (Fin n))}
    (hfeas : ∀ k, (x k, y k) ∈ mipUpperFeasible f g (Λ k) Γ (ε k) N)
    (hopt : ∀ k, x k = mipUpperVal f g (Λ k) Γ (ε k) N)
    (hω : ∀ k, multisetOfFn (ω k) = configOfWeights (Λ k) (y k))
    {xbar : ℝ} {ωbar : Fin N → EuclideanSpace ℝ (Fin n)}
    (hacc : MapClusterPt (xbar, ωbar) atTop (fun k ↦ (x k, ω k))) :
    (xbar, multisetOfFn ωbar) ∈ mipUpperInterFeasible f A Γ N ∧
      xbar = mipUpperInterVal f A Γ N := by
  obtain ⟨φ, hφmono, hφtend⟩ := hacc.tendsto_subseq
  have hxφ : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xbar) :=
    continuous_fst.continuousAt.tendsto.comp hφtend
  have hωφ : Tendsto (fun j ↦ ω (φ j)) atTop (𝓝 ωbar) :=
    continuous_snd.continuousAt.tendsto.comp hφtend
  have hεpos : ∀ k, 0 < ε k := fun k ↦ (hΛ k).pos_of_nonempty (hAne.mono (subset_convexHull ℝ A))
  have hfeas_bar := upper_accum_feasible hf hAcpt hunif hε hεpos (fun k ↦ (hΛ k).1)
    (fun k ↦ (mem_mipUpperFeasible.1 (hfeas k)).1)
    (fun k ↦ (mem_mipUpperFeasible.1 (hfeas k)).2) hω hφmono hxφ hωφ
  refine ⟨hfeas_bar, le_antisymm
    ((isGreatest_mipUpperInter hf hAne hAcpt hΓne N).2 (mem_image_of_mem _ hfeas_bar)) ?_⟩
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hxφ fun j ↦ by
    rw [hopt (φ j)]
    exact mipUpperInterVal_le_mipUpperVal hf hAne hAcpt hg (hεpos (φ j)) (hΛ (φ j)) hΓ hΓne N

/-- Optimal-value convergence for the upper-bound MIPs to the intermediate upper-bound value as
$\varepsilon_k \to 0$. -/
theorem tendsto_mipUpperVal (hf : IsRadialKernel f) (hAne : A.Nonempty) (hAcpt : IsCompact A)
    (hg : IsControlFamily f A g) {Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A) (hΓne : Γ.Nonempty)
    (hunif : ∀ p ∈ Γ, UniformControlAtZeroInC A p g) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Λ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (ε k) (Λ k)) (N : ℕ) :
    Tendsto (fun k ↦ mipUpperVal f g (Λ k) Γ (ε k) N) atTop (𝓝 (mipUpperInterVal f A Γ N)) := by
  have hεpos : ∀ k, 0 < ε k := fun k ↦ (hΛ k).pos_of_nonempty (hAne.mono (subset_convexHull ℝ A))
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := exists_delta_finset Γ fun p hp ↦
    hunif p hp ((η / 2) / ((N : ℝ) + 1)) (by positivity)
  filter_upwards [eventually_mem_Icc_of_tendsto_zero hε hεpos hδ₀pos] with k hk
  have hlower := mipUpperInterVal_le_mipUpperVal hf hAne hAcpt hg (hεpos k) (hΛ k) hΓ hΓne N
  have hΛne : (Λ k).Nonempty := (hΛ k).nonempty (hAne.mono (subset_convexHull ℝ A))
  obtain ⟨⟨xk, yk⟩, hxyk, hxkeq⟩ :=
    (isGreatest_mipUpper (f := f) (g := g) (εΛ := ε k) (N := N) (Or.inl hΛne) hΓne).1
  rw [mem_mipUpperFeasible] at hxyk
  have hmem := mem_multisetConfig.1 (configOfWeights_mem_multisetConfig hxyk.1)
  have hshift : (xk - η / 2, configOfWeights (Λ k) yk) ∈ mipUpperInterFeasible f A Γ N :=
    mem_mipUpperInterFeasible.2 ⟨mem_multisetConfig.2
      ⟨hmem.1, fun c hc ↦ (hΛ k).1 (hmem.2 c hc)⟩,
      upper_shift_feasible (hΛ k).1 hxyk.1 (half_pos hη).le hxyk.2
        fun p hp c hc ↦ hδ₀ p hp c hc (ε k) hk⟩
  have hupper : mipUpperVal f g (Λ k) Γ (ε k) N - η / 2 ≤ mipUpperInterVal f A Γ N := by
    rw [← hxkeq]
    exact (isGreatest_mipUpperInter hf hAne hAcpt hΓne N).2 (mem_image_of_mem _ hshift)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Existence of an accumulation point $(\bar x, \bar \omega)$ for any sequence of optimal
solutions of the upper-bound MIPs (via compactness of $\mathrm{conv}(A)$). -/
theorem exists_mapClusterPt_mipUpper (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) (hg : IsControlFamily f A g) {Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A) (hΓne : Γ.Nonempty)
    (hunif : ∀ p ∈ Γ, UniformControlAtZeroInC A p g) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Λ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (ε k) (Λ k))
    {N : ℕ} {x : ℕ → ℝ} {y : ∀ k, Λ k → ℕ} {ω : ℕ → (Fin N → EuclideanSpace ℝ (Fin n))}
    (hopt : ∀ k, x k = mipUpperVal f g (Λ k) Γ (ε k) N)
    (hω : ∀ k, multisetOfFn (ω k) = configOfWeights (Λ k) (y k)) :
    ∃ (xbar : ℝ) (ωbar : Fin N → EuclideanSpace ℝ (Fin n)),
      MapClusterPt (xbar, ωbar) atTop (fun k ↦ (x k, ω k)) := by
  have hx_tend : Tendsto x atTop (𝓝 (mipUpperInterVal f A Γ N)) := by
    rw [show x = fun k ↦ mipUpperVal f g (Λ k) Γ (ε k) N from funext hopt]
    exact tendsto_mipUpperVal hf hAne hAcpt hg hΓ hΓne hunif hε hΛ N
  have hAcpt_conv : IsCompact (convexHull ℝ A) := hAcpt.convexHull
  have hKcpt : IsCompact (Set.pi Set.univ fun _ : Fin N ↦ convexHull ℝ A) :=
    isCompact_univ_pi fun _ ↦ hAcpt_conv
  have hωK : ∀ k, ω k ∈ Set.pi Set.univ fun _ : Fin N ↦ convexHull ℝ A := fun k i _ ↦ by
    have hmem : ω k i ∈ configOfWeights (Λ k) (y k) := by
      rw [← hω k]; exact mem_multisetOfFn.2 ⟨i, rfl⟩
    obtain ⟨c, _, hceq⟩ := mem_configOfWeights.1 hmem
    rw [← hceq]; exact (hΛ k).1 c.2
  obtain ⟨ωbar, _, φ, hφmono, hωφ⟩ := hKcpt.tendsto_subseq hωK
  exact ⟨mipUpperInterVal f A Γ N, ωbar,
    mapClusterPt_of_tendsto_subseq hφmono ((hx_tend.comp hφmono.tendsto_atTop).prodMk_nhds hωφ)⟩

/-- Binary-variable analogue of `thm_upper_convergence`: using $(\varepsilon_k, N)$-nets
$\Lambda_k$ of $\mathrm{conv}(A)$, any accumulation point $(\bar x, \bar \omega)$ of binary-weight
optimal solutions of the upper-bound MIPs yields an optimal solution of the intermediate
upper-bound program. -/
theorem thm_upper_convergence_binary (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) (hg : IsControlFamily f A g) {Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A) (hΓne : Γ.Nonempty)
    (hunif : ∀ p ∈ Γ, UniformControlAtZeroInC A p g) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Λ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hΛ : ∀ k, IsOrderEpsNet (convexHull ℝ A) (ε k) N (Λ k))
    {x : ℕ → ℝ} {y : ∀ k, Λ k → ℕ} {ω : ℕ → (Fin N → EuclideanSpace ℝ (Fin n))}
    (hfeas : ∀ k, (x k, y k) ∈ mipUpperBinaryFeasible f g (Λ k) Γ (ε k) N)
    (hopt : ∀ k, x k = mipUpperBinaryVal f g (Λ k) Γ (ε k) N)
    (hω : ∀ k, multisetOfFn (ω k) = configOfWeights (Λ k) (y k))
    {xbar : ℝ} {ωbar : Fin N → EuclideanSpace ℝ (Fin n)}
    (hacc : MapClusterPt (xbar, ωbar) atTop (fun k ↦ (x k, ω k))) :
    (xbar, multisetOfFn ωbar) ∈ mipUpperInterFeasible f A Γ N ∧
      xbar = mipUpperInterVal f A Γ N := by
  obtain ⟨φ, hφmono, hφtend⟩ := hacc.tendsto_subseq
  have hxφ : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xbar) :=
    continuous_fst.continuousAt.tendsto.comp hφtend
  have hωφ : Tendsto (fun j ↦ ω (φ j)) atTop (𝓝 ωbar) :=
    continuous_snd.continuousAt.tendsto.comp hφtend
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hx0 : ∀ k, x k = 0 := fun k ↦ (hopt k).trans (mipUpperBinaryVal_zero hΓne)
    have hxbar0 : xbar = 0 := tendsto_nhds_unique hxφ (by simp [hx0])
    have hms0 : multisetOfFn ωbar = 0 := Multiset.card_eq_zero.1 (card_multisetOfFn ωbar)
    refine ⟨mem_mipUpperInterFeasible.2 ⟨mem_multisetConfig.2 ⟨by simp [hms0],
      fun c hc ↦ False.elim (by simp [hms0] at hc)⟩, fun _ _ ↦ by simp [hxbar0, hms0]⟩,
      hxbar0.trans (mipUpperInterVal_zero hf hAne hAcpt hΓne).symm⟩
  · have hεpos : ∀ k, 0 < ε k := fun k ↦
      (hΛ k).pos_of_nonempty (hAne.mono (subset_convexHull ℝ A)) hNpos
    have hfeas_bar := upper_accum_feasible hf hAcpt hunif hε hεpos
      (fun k ↦ (isOrderEpsNet_iff.1 (hΛ k)).1)
      (fun k ↦ (mem_mipUpperBinaryFeasible.1 (hfeas k)).2.1)
      (fun k ↦ (mem_mipUpperBinaryFeasible.1 (hfeas k)).2.2) hω hφmono hxφ hωφ
    refine ⟨hfeas_bar, le_antisymm
      ((isGreatest_mipUpperInter hf hAne hAcpt hΓne N).2 (mem_image_of_mem _ hfeas_bar)) ?_⟩
    obtain ⟨⟨x₀, C₀⟩, hC₀, hx₀eq⟩ := (isGreatest_mipUpperInter hf hAne hAcpt hΓne N).1
    rw [mem_mipUpperInterFeasible] at hC₀
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hxφ fun j ↦ ?_
    rw [hopt (φ j), ← hx₀eq]
    obtain ⟨y', hy'bin, hy'sum, hy'bd⟩ :=
      lemma_upper_bound_binary hg (hεpos (φ j)) (hΛ (φ j)) hΓ hC₀.1 x₀ hC₀.2
    exact (isGreatest_mipUpperBinary ((hΛ (φ j)).le_card (hAne.mono (subset_convexHull ℝ A)))
      hΓne).2 ⟨(x₀, y'), mem_mipUpperBinaryFeasible.2 ⟨hy'bin, hy'sum, hy'bd⟩, rfl⟩

/-- Optimal-value convergence for the binary upper-bound MIPs to the intermediate upper-bound
value as $\varepsilon_k \to 0$. -/
theorem tendsto_mipUpperBinaryVal (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) (hg : IsControlFamily f A g) {Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A) (hΓne : Γ.Nonempty)
    (hunif : ∀ p ∈ Γ, UniformControlAtZeroInC A p g) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Λ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hΛ : ∀ k, IsOrderEpsNet (convexHull ℝ A) (ε k) N (Λ k)) :
    Tendsto (fun k ↦ mipUpperBinaryVal f g (Λ k) Γ (ε k) N) atTop
      (𝓝 (mipUpperInterVal f A Γ N)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp_rw [mipUpperBinaryVal_zero hΓne, mipUpperInterVal_zero hf hAne hAcpt hΓne]
    exact tendsto_const_nhds
  · have hεpos : ∀ k, 0 < ε k := fun k ↦
      (hΛ k).pos_of_nonempty (hAne.mono (subset_convexHull ℝ A)) hNpos
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := exists_delta_finset Γ fun p hp ↦
      hunif p hp ((η / 2) / ((N : ℝ) + 1)) (by positivity)
    filter_upwards [eventually_mem_Icc_of_tendsto_zero hε hεpos hδ₀pos] with k hk
    have hNcard : N ≤ (Λ k).card := (hΛ k).le_card (hAne.mono (subset_convexHull ℝ A))
    obtain ⟨⟨x₀, C₀⟩, hC₀, hx₀eq⟩ := (isGreatest_mipUpperInter hf hAne hAcpt hΓne N).1
    rw [mem_mipUpperInterFeasible] at hC₀
    have hlower : mipUpperInterVal f A Γ N ≤ mipUpperBinaryVal f g (Λ k) Γ (ε k) N := by
      rw [← hx₀eq]
      obtain ⟨y', hy'bin, hy'sum, hy'bd⟩ :=
        lemma_upper_bound_binary hg (hεpos k) (hΛ k) hΓ hC₀.1 x₀ hC₀.2
      exact (isGreatest_mipUpperBinary hNcard hΓne).2
        ⟨(x₀, y'), mem_mipUpperBinaryFeasible.2 ⟨hy'bin, hy'sum, hy'bd⟩, rfl⟩
    obtain ⟨⟨xk, yk⟩, hxyk, hxkeq⟩ :=
      (isGreatest_mipUpperBinary (f := f) (g := g) (εΛ := ε k) hNcard hΓne).1
    rw [mem_mipUpperBinaryFeasible] at hxyk
    have hmem := mem_multisetConfig.1 (configOfWeights_mem_multisetConfig hxyk.2.1)
    have hshift : (xk - η / 2, configOfWeights (Λ k) yk) ∈ mipUpperInterFeasible f A Γ N :=
      mem_mipUpperInterFeasible.2 ⟨mem_multisetConfig.2
        ⟨hmem.1, fun c hc ↦ (isOrderEpsNet_iff.1 (hΛ k)).1 (hmem.2 c hc)⟩,
        upper_shift_feasible (isOrderEpsNet_iff.1 (hΛ k)).1 hxyk.2.1 (half_pos hη).le hxyk.2.2
          fun p hp c hc ↦ hδ₀ p hp c hc (ε k) hk⟩
    have hupper : mipUpperBinaryVal f g (Λ k) Γ (ε k) N - η / 2 ≤ mipUpperInterVal f A Γ N := by
      rw [← hxkeq]
      exact (isGreatest_mipUpperInter hf hAne hAcpt hΓne N).2 (mem_image_of_mem _ hshift)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Corollary of `thm_upper_convergence` for the canonical local control family
`canonicalControl f` on compact nonempty $A$. -/
theorem thm_upper_convergence_canonicalControl (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) {Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A) (hΓne : Γ.Nonempty)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Λ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (ε k) (Λ k))
    {N : ℕ} {x : ℕ → ℝ} {y : ∀ k, Λ k → ℕ} {ω : ℕ → (Fin N → EuclideanSpace ℝ (Fin n))}
    (hfeas : ∀ k, (x k, y k) ∈ mipUpperFeasible f (canonicalControl f) (Λ k) Γ (ε k) N)
    (hopt : ∀ k, x k = mipUpperVal f (canonicalControl f) (Λ k) Γ (ε k) N)
    (hω : ∀ k, multisetOfFn (ω k) = configOfWeights (Λ k) (y k))
    {xbar : ℝ} {ωbar : Fin N → EuclideanSpace ℝ (Fin n)}
    (hacc : MapClusterPt (xbar, ωbar) atTop (fun k ↦ (x k, ω k))) :
    (xbar, multisetOfFn ωbar) ∈ mipUpperInterFeasible f A Γ N ∧
      xbar = mipUpperInterVal f A Γ N :=
  thm_upper_convergence hf hAne hAcpt
    (isControlFamily_canonicalControl hf.continuousOn hf.antitoneOn A) hΓ hΓne
    (fun _ hp ↦ (uniformControlAtZero_canonicalControl hf.continuousOn hf.antitoneOn hAne
      hAcpt).inC (hΓ hp)) hε hΛ hfeas hopt hω hacc

/-- Corollary of `thm_upper_convergence` for global Lipschitz control families
$g_{c, p}(\varepsilon) = L \varepsilon$. -/
theorem thm_upper_convergence_lipschitz (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s ≥ 0, ∀ t ≥ 0, |f s - f t| ≤ L * |s - t|)
    {Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A) (hΓne : Γ.Nonempty)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {Λ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (ε k) (Λ k))
    {N : ℕ} {x : ℕ → ℝ} {y : ∀ k, Λ k → ℕ} {ω : ℕ → (Fin N → EuclideanSpace ℝ (Fin n))}
    (hfeas : ∀ k, (x k, y k) ∈ mipUpperFeasible f (fun _ _ e ↦ L * e) (Λ k) Γ (ε k) N)
    (hopt : ∀ k, x k = mipUpperVal f (fun _ _ e ↦ L * e) (Λ k) Γ (ε k) N)
    (hω : ∀ k, multisetOfFn (ω k) = configOfWeights (Λ k) (y k))
    {xbar : ℝ} {ωbar : Fin N → EuclideanSpace ℝ (Fin n)}
    (hacc : MapClusterPt (xbar, ωbar) atTop (fun k ↦ (x k, ω k))) :
    (xbar, multisetOfFn ωbar) ∈ mipUpperInterFeasible f A Γ N ∧
      xbar = mipUpperInterVal f A Γ N :=
  thm_upper_convergence hf hAne hAcpt (isControlFamily_lipschitz A hL hlip) hΓ hΓne
    (fun _ hp ↦ (uniformControlAtZero_lipschitz A hL).inC (hΓ hp)) hε hΛ hfeas hopt hω hacc

end UpperConvergence

section FullConvergence

/-- As $\varepsilon_{\Lambda, k} \to 0$ for $\varepsilon_{\Lambda, k}$-nets $\Lambda_k$ of
$\mathrm{conv}(A)$, the intermediate lower-bound value converges to $\mathcal{P}_f(A)$. -/
theorem tendsto_mipLowerInterVal_maxPolarization (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) {εΛ : ℕ → ℝ} (hεΛ : Tendsto εΛ atTop (𝓝 0))
    {Λ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (εΛ k) (Λ k)) (N : ℕ) :
    Tendsto (fun k ↦ mipLowerInterVal f A (Λ k) N) atTop (𝓝 (maxPolarization f A N)) := by
  have hεpos : ∀ k, 0 < εΛ k := fun k ↦ (hΛ k).pos_of_nonempty (hAne.mono (subset_convexHull ℝ A))
  obtain ⟨C₀, hC₀mem, _, _, hC₀eq⟩ := isGreatest_maxPolarization hf hAne hAcpt N
  obtain ⟨ω₀, hω₀⟩ := exists_multisetOfFn_eq C₀
  have hcard : C₀.card = N := (mem_multisetConfig.1 hC₀mem).1; subst hcard
  have hω₀K : ∀ i : Fin C₀.card, ω₀ i ∈ convexHull ℝ A := fun i ↦
    (mem_multisetConfig.1 hC₀mem).2 (ω₀ i) (hω₀ ▸ mem_multisetOfFn.2 ⟨i, rfl⟩)
  have hcont := continuous_polarization_ofFn hf.continuousOn (fun _ ht ↦ hf.nonneg ht)
    hAne hAcpt C₀.card
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδpos, hδ⟩ := (Metric.continuous_iff.1 hcont) ω₀ (η / 2) (half_pos hη)
  filter_upwards [eventually_mem_Icc_of_tendsto_zero hεΛ hεpos hδpos] with k hk
  have hΛne : (Λ k).Nonempty := (hΛ k).nonempty (hAne.mono (subset_convexHull ℝ A))
  have hupper := mipLowerInterVal_le_maxPolarization hf hAne hAcpt (N := C₀.card) (hΛ k).1
    (Or.inl hΛne)
  choose ω' hω'Λ hω'dist using fun i : Fin C₀.card ↦ (hΛ k).2 (ω₀ i) (hω₀K i)
  have hpol_close := hδ ω' ((dist_pi_lt_iff hδpos).2 fun i ↦ by
    rw [dist_comm]; exact (hω'dist i).trans_le hk.2)
  rw [hω₀, hC₀eq, Real.dist_eq, abs_lt] at hpol_close
  obtain ⟨y', hy'sum, hy'cfg⟩ := exists_weights_of_mem_multisetConfig
    (multisetOfFn_mem_multisetConfig hω'Λ)
  have hfeas : (polarization f A (multisetOfFn ω'), y') ∈
      mipLowerInterFeasible f A (Λ k) C₀.card := mem_mipLowerInterFeasible.2
    ⟨hy'sum, fun p hp ↦ by
      rw [← potential_configOfWeights, hy'cfg]
      exact polarization_le_potential (fun _ ht ↦ hf.nonneg ht) hp (multisetOfFn ω')⟩
  have hlower := (isGreatest_mipLowerInter hf hAne (Or.inl hΛne)).2 (mem_image_of_mem _ hfeas)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- As $\varepsilon_{\Gamma, k} \to 0$ for $\varepsilon_{\Gamma, k}$-nets $\Gamma_k$ of $A$,
the intermediate upper-bound value converges to $\mathcal{P}_f(A)$. -/
theorem tendsto_mipUpperInterVal_maxPolarization (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) {εΓ : ℕ → ℝ} (hεΓ : Tendsto εΓ atTop (𝓝 0))
    {Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (hΓ : ∀ k, IsEpsNet A (εΓ k) (Γ k)) (N : ℕ) :
    Tendsto (fun k ↦ mipUpperInterVal f A (Γ k) N) atTop (𝓝 (maxPolarization f A N)) := by
  have hεpos : ∀ k, 0 < εΓ k := fun k ↦ (hΓ k).pos_of_nonempty hAne
  have hctrl := isControlFamily_canonicalControl (n := n) hf.continuousOn hf.antitoneOn A
  have hunif := uniformControlAtZero_canonicalControl hf.continuousOn hf.antitoneOn hAne hAcpt
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδpos, hδ⟩ := hunif ((η / 2) / ((N : ℝ) + 1)) (by positivity)
  filter_upwards [eventually_mem_Icc_of_tendsto_zero hεΓ hεpos hδpos] with k hk
  have hΓne : (Γ k).Nonempty := (hΓ k).nonempty hAne
  have hlower := maxPolarization_le_mipUpperInterVal hf hAne hAcpt (hΓ k).1 hΓne N
  obtain ⟨⟨xk, Ck⟩, hCk, hxkeq⟩ := (isGreatest_mipUpperInter hf hAne hAcpt hΓne N).1
  rw [mem_mipUpperInterFeasible] at hCk
  have hshift : (xk - η / 2, Ck) ∈ sipFeasible f A N := by
    refine mem_sipFeasible.2 ⟨hCk.1, fun p hpA ↦ ?_⟩
    obtain ⟨p', hp'Γ, hpp'⟩ := (hΓ k).2 p hpA
    have hp'A : p' ∈ A := (hΓ k).1 hp'Γ
    have hpot_diff : potential f p' Ck - potential f p Ck ≤ η / 2 := by
      rcases mem_multisetConfig.1 hCk.1 with ⟨hCkcard, hCkK⟩
      obtain ⟨ω, hω⟩ := exists_multisetOfFn_eq Ck
      rw [← hω, potential_ofFn, potential_ofFn, ← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin Ck.card,
          f (dist p' (ω i)) - f (dist p (ω i)) ≤ (η / 2) / ((N : ℝ) + 1) := fun i ↦ by
        have hciK : ω i ∈ convexHull ℝ A := hCkK (ω i) (hω ▸ mem_multisetOfFn.2 ⟨i, rfl⟩)
        have h1 := hctrl.dist_right_le hciK hp'A hpA
        have hdp : dist p' p ≤ εΓ k := by rw [dist_comm]; exact hpp'.le
        have h2 := (hctrl.monotoneOn hciK hp'A) (mem_Ici.mpr dist_nonneg)
          (mem_Ici.mpr (hεpos k).le) hdp
        rw [dist_comm p' (ω i), dist_comm p (ω i)]
        exact (le_abs_self _).trans (h1.trans (h2.trans (hδ (ω i) hciK p' hp'A (εΓ k) hk)))
      calc ∑ i : Fin Ck.card, (f (dist p' (ω i)) - f (dist p (ω i)))
          ≤ ∑ _i : Fin Ck.card, ((η / 2) / ((N : ℝ) + 1)) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (N : ℝ) * ((η / 2) / ((N : ℝ) + 1)) := by simp [hCkcard]
        _ ≤ η / 2 := mul_div_succ_le N (half_pos hη).le
    linarith [hCk.2 p' hp'Γ]
  have hupper : mipUpperInterVal f A (Γ k) N - η / 2 ≤ maxPolarization f A N := by
    rw [← hxkeq]; exact (isGreatest_sip hf hAne hAcpt N).2 (mem_image_of_mem _ hshift)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Under joint uniform vanishing of $g$ at $0$, the lower-bound MIP value converges to
$\mathcal{P}_f(A)$ as $\varepsilon_{\Lambda, k}, \varepsilon_{\Gamma, k} \to 0$. -/
theorem tendsto_mipLowerVal_maxPolarization (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) (hg : IsControlFamily f A g) (hunif : UniformControlAtZero A g)
    {εΛ εΓ : ℕ → ℝ} (hεΛ : Tendsto εΛ atTop (𝓝 0)) (hεΓ : Tendsto εΓ atTop (𝓝 0))
    {Λ Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (εΛ k) (Λ k))
    (hΓ : ∀ k, IsEpsNet A (εΓ k) (Γ k)) (N : ℕ) :
    Tendsto (fun k ↦ mipLowerVal f g (Λ k) (Γ k) (εΓ k) N) atTop
      (𝓝 (maxPolarization f A N)) := by
  have hεΛpos : ∀ k, 0 < εΛ k := fun k ↦ (hΛ k).pos_of_nonempty (hAne.mono (subset_convexHull ℝ A))
  have hεΓpos : ∀ k, 0 < εΓ k := fun k ↦ (hΓ k).pos_of_nonempty hAne
  have hinter := tendsto_mipLowerInterVal_maxPolarization hf hAne hAcpt hεΛ hΛ N
  rw [Metric.tendsto_nhds] at hinter ⊢; intro η hη
  obtain ⟨δ, hδpos, hδ⟩ := hunif ((η / 3) / ((N : ℝ) + 1)) (by positivity)
  filter_upwards [hinter (η / 3) (by positivity),
    eventually_mem_Icc_of_tendsto_zero hεΓ hεΓpos hδpos] with k hk_int hk_ε
  have hhier := mip_hierarchy hf hAne hAcpt hg (hεΛpos k) (hεΓpos k) (hΛ k) (hΓ k) N
  have hΛne : (Λ k).Nonempty := (hΛ k).nonempty (hAne.mono (subset_convexHull ℝ A))
  have hΓne : (Γ k).Nonempty := (hΓ k).nonempty hAne
  obtain ⟨⟨xk, yk⟩, hxyk, hxkeq⟩ := (isGreatest_mipLowerInter hf hAne (Or.inl hΛne)).1
  rw [mem_mipLowerInterFeasible] at hxyk
  have hshift : (xk - η / 3, yk) ∈ mipLowerFeasible f g (Λ k) (Γ k) (εΓ k) N :=
    mem_mipLowerFeasible.2 ⟨hxyk.1, lower_shift_feasible (hΓ k).1 hxyk.1 hxyk.2 (by positivity)
      fun c hc p hp ↦ hδ c ((hΛ k).1 hc) p hp (εΓ k) hk_ε⟩
  have hlow : mipLowerInterVal f A (Λ k) N - η / 3 ≤ mipLowerVal f g (Λ k) (Γ k) (εΓ k) N := by
    rw [← hxkeq]; exact (isGreatest_mipLower (Or.inl hΛne) hΓne).2 (mem_image_of_mem _ hshift)
  rw [Real.dist_eq, abs_lt] at hk_int ⊢; constructor <;> linarith [hhier.1, hhier.2.1]

/-- Under joint uniform vanishing of $g$ at $0$, the upper-bound MIP value converges to
$\mathcal{P}_f(A)$ as $\varepsilon_{\Lambda, k}, \varepsilon_{\Gamma, k} \to 0$. -/
theorem tendsto_mipUpperVal_maxPolarization (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) (hg : IsControlFamily f A g) (hunif : UniformControlAtZero A g)
    {εΛ εΓ : ℕ → ℝ} (hεΛ : Tendsto εΛ atTop (𝓝 0)) (hεΓ : Tendsto εΓ atTop (𝓝 0))
    {Λ Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (εΛ k) (Λ k))
    (hΓ : ∀ k, IsEpsNet A (εΓ k) (Γ k)) (N : ℕ) :
    Tendsto (fun k ↦ mipUpperVal f g (Λ k) (Γ k) (εΛ k) N) atTop
      (𝓝 (maxPolarization f A N)) := by
  have hεΛpos : ∀ k, 0 < εΛ k := fun k ↦ (hΛ k).pos_of_nonempty (hAne.mono (subset_convexHull ℝ A))
  have hεΓpos : ∀ k, 0 < εΓ k := fun k ↦ (hΓ k).pos_of_nonempty hAne
  have hinter := tendsto_mipUpperInterVal_maxPolarization hf hAne hAcpt hεΓ hΓ N
  rw [Metric.tendsto_nhds] at hinter ⊢; intro η hη
  obtain ⟨δ, hδpos, hδ⟩ := hunif ((η / 3) / ((N : ℝ) + 1)) (by positivity)
  filter_upwards [hinter (η / 3) (by positivity),
    eventually_mem_Icc_of_tendsto_zero hεΛ hεΛpos hδpos] with k hk_int hk_ε
  have hhier := mip_hierarchy hf hAne hAcpt hg (hεΛpos k) (hεΓpos k) (hΛ k) (hΓ k) N
  have hΛne : (Λ k).Nonempty := (hΛ k).nonempty (hAne.mono (subset_convexHull ℝ A))
  have hΓne : (Γ k).Nonempty := (hΓ k).nonempty hAne
  obtain ⟨⟨xk, yk⟩, hxyk, hxkeq⟩ :=
    (isGreatest_mipUpper (f := f) (g := g) (εΛ := εΛ k) (N := N) (Or.inl hΛne) hΓne).1
  rw [mem_mipUpperFeasible] at hxyk
  have hmem := mem_multisetConfig.1 (configOfWeights_mem_multisetConfig hxyk.1)
  have hshift : (xk - η / 3, configOfWeights (Λ k) yk) ∈ mipUpperInterFeasible f A (Γ k) N :=
    mem_mipUpperInterFeasible.2 ⟨mem_multisetConfig.2
      ⟨hmem.1, fun c hc ↦ (hΛ k).1 (hmem.2 c hc)⟩,
      upper_shift_feasible (hΛ k).1 hxyk.1 (by positivity) hxyk.2
        fun p hp c hc ↦ hδ c hc p ((hΓ k).1 hp) (εΛ k) hk_ε⟩
  have hup : mipUpperVal f g (Λ k) (Γ k) (εΛ k) N - η / 3 ≤ mipUpperInterVal f A (Γ k) N := by
    rw [← hxkeq]
    exact (isGreatest_mipUpperInter hf hAne hAcpt hΓne N).2 (mem_image_of_mem _ hshift)
  rw [Real.dist_eq, abs_lt] at hk_int ⊢; constructor <;> linarith [hhier.2.2.1, hhier.2.2.2]

/-- Binary lower-bound MIP convergence to $\mathcal{P}_f(A)$ for
$(\varepsilon_{\Lambda, k}, N)$-nets $\Lambda_k$ of $\mathrm{conv}(A)$ and
$\varepsilon_{\Gamma, k}$-nets $\Gamma_k$ of $A$. -/
theorem tendsto_mipLowerBinaryVal_maxPolarization (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) (hg : IsControlFamily f A g) (hunif : UniformControlAtZero A g)
    {εΛ εΓ : ℕ → ℝ} (hεΛ : Tendsto εΛ atTop (𝓝 0)) (hεΓ : Tendsto εΓ atTop (𝓝 0))
    {Λ Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hΛ : ∀ k, IsOrderEpsNet (convexHull ℝ A) (εΛ k) N (Λ k))
    (hΓ : ∀ k, IsEpsNet A (εΓ k) (Γ k)) :
    Tendsto (fun k ↦ mipLowerBinaryVal f g (Λ k) (Γ k) (εΓ k) N) atTop
      (𝓝 (maxPolarization f A N)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp_rw [fun k ↦ mipLowerBinaryVal_zero (f := f) (g := g) (Λ := Λ k) (ε := εΓ k)
      ((hΓ k).nonempty hAne), maxPolarization_zero hf hAne hAcpt]
    exact tendsto_const_nhds
  · have hεΛpos : ∀ k, 0 < εΛ k := fun k ↦
      (hΛ k).pos_of_nonempty (hAne.mono (subset_convexHull ℝ A)) hNpos
    have hεΓpos : ∀ k, 0 < εΓ k := fun k ↦ (hΓ k).pos_of_nonempty hAne
    obtain ⟨⟨x₀, C₀⟩, hC₀, hx₀eq⟩ := (isGreatest_sip hf hAne hAcpt N).1
    rw [mem_sipFeasible] at hC₀
    obtain ⟨ω₀, hω₀⟩ := exists_multisetOfFn_eq C₀
    have hcard : C₀.card = N := (mem_multisetConfig.1 hC₀.1).1; subst hcard
    have hω₀K : ∀ i : Fin C₀.card, ω₀ i ∈ convexHull ℝ A := fun i ↦
      (mem_multisetConfig.1 hC₀.1).2 (ω₀ i) (hω₀ ▸ mem_multisetOfFn.2 ⟨i, rfl⟩)
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨δ, hδpos, hδ⟩ := hunif ((η / 4) / ((C₀.card : ℝ) + 1)) (by positivity)
    filter_upwards [eventually_mem_Icc_of_tendsto_zero hεΛ hεΛpos hδpos,
      eventually_mem_Icc_of_tendsto_zero hεΓ hεΓpos hδpos] with k hkΛ hkΓ
    have hΓne : (Γ k).Nonempty := (hΓ k).nonempty hAne
    have hNcard : C₀.card ≤ (Λ k).card := (hΛ k).le_card (hAne.mono (subset_convexHull ℝ A))
    have hΛne : (Λ k).Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hNpos hNcard)
    have hΛsub := (isOrderEpsNet_iff.1 (hΛ k)).1
    have hupper : mipLowerBinaryVal f g (Λ k) (Γ k) (εΓ k) C₀.card ≤
        maxPolarization f A C₀.card :=
      (mipLowerBinaryVal_le_mipLowerVal hNcard hΓne).trans
        ((mipLowerVal_le_mipLowerInterVal hf hAne hg (hεΓpos k) hΛsub (Or.inl hΛne)
          (hΓ k)).trans (mipLowerInterVal_le_maxPolarization hf hAne hAcpt hΛsub (Or.inl hΛne)))
    obtain ⟨ω', hω'inj, hω'prop⟩ := exists_inj_near_of_isOrderEpsNet (hΛ k) ω₀ hω₀K
    classical
    let S := Finset.univ.image ω'
    have hSsub : S ⊆ Λ k := fun c hc ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc; exact (hω'prop i).1
    have hScard : S.card = C₀.card := by
      rw [Finset.card_image_of_injective _ hω'inj, Finset.card_fin]
    have hSval : S.val = multisetOfFn ω' := by
      rw [multisetOfFn_eq_map_univ]; exact Finset.image_val_of_injOn hω'inj.injOn
    obtain ⟨y, hybin, hysum, hycfg⟩ := exists_binary_weights_of_finset hSsub
    have hfeas_y : (x₀ - η / 2, y) ∈ mipLowerBinaryFeasible f g (Λ k) (Γ k) (εΓ k) C₀.card := by
      refine mem_mipLowerBinaryFeasible.2 ⟨hybin, hysum.trans hScard, fun p hpΓ ↦ ?_⟩
      have hpA : p ∈ A := (hΓ k).1 hpΓ
      have hxp : x₀ ≤ ∑ i : Fin C₀.card, f (dist (ω₀ i) p) := by
        have h1 := hC₀.2 p hpA; rw [← hω₀, potential_ofFn] at h1
        simpa only [dist_comm p] using h1
      have hsum_eq : ∑ c : Λ k, (y c : ℝ) * (f (dist c.1 p) - g c.1 p (εΓ k)) =
          ∑ i : Fin C₀.card, (f (dist (ω' i) p) - g (ω' i) p (εΓ k)) := by
        rw [← map_sum_configOfWeights (Λ k) y (fun c ↦ f (dist c p) - g c p (εΓ k)),
          hycfg, hSval, multisetOfFn_eq_map_univ, Multiset.map_map]; rfl
      rw [hsum_eq]
      have hterm : ∀ i : Fin C₀.card,
          f (dist (ω₀ i) p) - 2 * ((η / 4) / ((C₀.card : ℝ) + 1)) ≤
            f (dist (ω' i) p) - g (ω' i) p (εΓ k) := fun i ↦ by
        have hc'K : ω' i ∈ convexHull ℝ A := hΛsub (hω'prop i).1
        have h1 := hg.dist_left_le hc'K (hω₀K i) hpA
        have h2 := (hg.monotoneOn hc'K hpA) (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr (hεΛpos k).le)
          (hω'prop i).2.le
        have h3 := hδ (ω' i) hc'K p hpA (εΛ k) hkΛ
        have h4 := hδ (ω' i) hc'K p hpA (εΓ k) hkΓ
        linarith [(neg_le_abs _).trans (h1.trans (h2.trans h3))]
      have hbd := mul_div_succ_le C₀.card (show 0 ≤ η / 4 by positivity)
      calc x₀ - η / 2
          ≤ (∑ i : Fin C₀.card, f (dist (ω₀ i) p)) -
              (C₀.card : ℝ) * (2 * ((η / 4) / ((C₀.card : ℝ) + 1))) := by linarith
        _ = ∑ i : Fin C₀.card, (f (dist (ω₀ i) p) - 2 * ((η / 4) / ((C₀.card : ℝ) + 1))) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin C₀.card, (f (dist (ω' i) p) - g (ω' i) p (εΓ k)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
    have hlower : maxPolarization f A C₀.card - η / 2 ≤
        mipLowerBinaryVal f g (Λ k) (Γ k) (εΓ k) C₀.card := by
      rw [← hx₀eq]
      exact (isGreatest_mipLowerBinary hNcard hΓne).2 (mem_image_of_mem _ hfeas_y)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Binary upper-bound MIP convergence to $\mathcal{P}_f(A)$ for
$(\varepsilon_{\Lambda, k}, N)$-nets $\Lambda_k$ of $\mathrm{conv}(A)$ and
$\varepsilon_{\Gamma, k}$-nets $\Gamma_k$ of $A$. -/
theorem tendsto_mipUpperBinaryVal_maxPolarization (hf : IsRadialKernel f) (hAne : A.Nonempty)
    (hAcpt : IsCompact A) (hg : IsControlFamily f A g) (hunif : UniformControlAtZero A g)
    {εΛ εΓ : ℕ → ℝ} (hεΛ : Tendsto εΛ atTop (𝓝 0)) (hεΓ : Tendsto εΓ atTop (𝓝 0))
    {Λ Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hΛ : ∀ k, IsOrderEpsNet (convexHull ℝ A) (εΛ k) N (Λ k))
    (hΓ : ∀ k, IsEpsNet A (εΓ k) (Γ k)) :
    Tendsto (fun k ↦ mipUpperBinaryVal f g (Λ k) (Γ k) (εΛ k) N) atTop
      (𝓝 (maxPolarization f A N)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp_rw [fun k ↦ mipUpperBinaryVal_zero (f := f) (g := g) (Λ := Λ k) (ε := εΛ k)
      ((hΓ k).nonempty hAne), maxPolarization_zero hf hAne hAcpt]
    exact tendsto_const_nhds
  · have hεΛpos : ∀ k, 0 < εΛ k := fun k ↦
      (hΛ k).pos_of_nonempty (hAne.mono (subset_convexHull ℝ A)) hNpos
    have hinter := tendsto_mipUpperInterVal_maxPolarization hf hAne hAcpt hεΓ hΓ N
    rw [Metric.tendsto_nhds] at hinter ⊢; intro η hη
    obtain ⟨δ, hδpos, hδ⟩ := hunif ((η / 3) / ((N : ℝ) + 1)) (by positivity)
    filter_upwards [hinter (η / 3) (by positivity),
      eventually_mem_Icc_of_tendsto_zero hεΛ hεΛpos hδpos] with k hk_int hk_ε
    have hΓne : (Γ k).Nonempty := (hΓ k).nonempty hAne
    have hNcard : N ≤ (Λ k).card := (hΛ k).le_card (hAne.mono (subset_convexHull ℝ A))
    have hlow1 := maxPolarization_le_mipUpperInterVal hf hAne hAcpt (hΓ k).1 hΓne N
    have hlow2 := mipUpperInterVal_le_mipUpperBinaryVal hf hAne hAcpt hg (hεΛpos k) (hΛ k) (hΓ k)
    obtain ⟨⟨xk, yk⟩, hxyk, hxkeq⟩ :=
      (isGreatest_mipUpperBinary (f := f) (g := g) (εΛ := εΛ k) hNcard hΓne).1
    rw [mem_mipUpperBinaryFeasible] at hxyk
    have hmem := mem_multisetConfig.1 (configOfWeights_mem_multisetConfig hxyk.2.1)
    have hshift : (xk - η / 3, configOfWeights (Λ k) yk) ∈ mipUpperInterFeasible f A (Γ k) N :=
      mem_mipUpperInterFeasible.2 ⟨mem_multisetConfig.2
        ⟨hmem.1, fun c hc ↦ (isOrderEpsNet_iff.1 (hΛ k)).1 (hmem.2 c hc)⟩,
        upper_shift_feasible (isOrderEpsNet_iff.1 (hΛ k)).1 hxyk.2.1 (by positivity) hxyk.2.2
          fun p hp c hc ↦ hδ c hc p ((hΓ k).1 hp) (εΛ k) hk_ε⟩
    have hup : mipUpperBinaryVal f g (Λ k) (Γ k) (εΛ k) N - η / 3 ≤
        mipUpperInterVal f A (Γ k) N := by
      rw [← hxkeq]
      exact (isGreatest_mipUpperInter hf hAne hAcpt hΓne N).2 (mem_image_of_mem _ hshift)
    rw [Real.dist_eq, abs_lt] at hk_int ⊢; constructor <;> linarith

/-- Full lower-bound MIP convergence to $\mathcal{P}_f(A)$ for the canonical local control family
`canonicalControl f` on compact nonempty $A$. -/
theorem tendsto_mipLowerVal_maxPolarization_canonicalControl (hf : IsRadialKernel f)
    (hAne : A.Nonempty) (hAcpt : IsCompact A)
    {εΛ εΓ : ℕ → ℝ} (hεΛ : Tendsto εΛ atTop (𝓝 0)) (hεΓ : Tendsto εΓ atTop (𝓝 0))
    {Λ Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (εΛ k) (Λ k))
    (hΓ : ∀ k, IsEpsNet A (εΓ k) (Γ k)) (N : ℕ) :
    Tendsto (fun k ↦ mipLowerVal f (canonicalControl f) (Λ k) (Γ k) (εΓ k) N) atTop
      (𝓝 (maxPolarization f A N)) :=
  tendsto_mipLowerVal_maxPolarization hf hAne hAcpt
    (isControlFamily_canonicalControl hf.continuousOn hf.antitoneOn A)
    (uniformControlAtZero_canonicalControl hf.continuousOn hf.antitoneOn hAne hAcpt)
    hεΛ hεΓ hΛ hΓ N

/-- Full lower-bound MIP convergence to $\mathcal{P}_f(A)$ for global Lipschitz control families
$g_{c, p}(\varepsilon) = L \varepsilon$. -/
theorem tendsto_mipLowerVal_maxPolarization_lipschitz (hf : IsRadialKernel f)
    (hAne : A.Nonempty) (hAcpt : IsCompact A) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s ≥ 0, ∀ t ≥ 0, |f s - f t| ≤ L * |s - t|)
    {εΛ εΓ : ℕ → ℝ} (hεΛ : Tendsto εΛ atTop (𝓝 0)) (hεΓ : Tendsto εΓ atTop (𝓝 0))
    {Λ Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (εΛ k) (Λ k))
    (hΓ : ∀ k, IsEpsNet A (εΓ k) (Γ k)) (N : ℕ) :
    Tendsto (fun k ↦ mipLowerVal f (fun _ _ e ↦ L * e) (Λ k) (Γ k) (εΓ k) N) atTop
      (𝓝 (maxPolarization f A N)) :=
  tendsto_mipLowerVal_maxPolarization hf hAne hAcpt
    (isControlFamily_lipschitz A hL hlip) (uniformControlAtZero_lipschitz A hL)
    hεΛ hεΓ hΛ hΓ N

/-- Full upper-bound MIP convergence to $\mathcal{P}_f(A)$ for the canonical local control family
`canonicalControl f` on compact nonempty $A$. -/
theorem tendsto_mipUpperVal_maxPolarization_canonicalControl (hf : IsRadialKernel f)
    (hAne : A.Nonempty) (hAcpt : IsCompact A)
    {εΛ εΓ : ℕ → ℝ} (hεΛ : Tendsto εΛ atTop (𝓝 0)) (hεΓ : Tendsto εΓ atTop (𝓝 0))
    {Λ Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (εΛ k) (Λ k))
    (hΓ : ∀ k, IsEpsNet A (εΓ k) (Γ k)) (N : ℕ) :
    Tendsto (fun k ↦ mipUpperVal f (canonicalControl f) (Λ k) (Γ k) (εΛ k) N) atTop
      (𝓝 (maxPolarization f A N)) :=
  tendsto_mipUpperVal_maxPolarization hf hAne hAcpt
    (isControlFamily_canonicalControl hf.continuousOn hf.antitoneOn A)
    (uniformControlAtZero_canonicalControl hf.continuousOn hf.antitoneOn hAne hAcpt)
    hεΛ hεΓ hΛ hΓ N

/-- Full upper-bound MIP convergence to $\mathcal{P}_f(A)$ for global Lipschitz control families
$g_{c, p}(\varepsilon) = L \varepsilon$. -/
theorem tendsto_mipUpperVal_maxPolarization_lipschitz (hf : IsRadialKernel f)
    (hAne : A.Nonempty) (hAcpt : IsCompact A) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s ≥ 0, ∀ t ≥ 0, |f s - f t| ≤ L * |s - t|)
    {εΛ εΓ : ℕ → ℝ} (hεΛ : Tendsto εΛ atTop (𝓝 0)) (hεΓ : Tendsto εΓ atTop (𝓝 0))
    {Λ Γ : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : ∀ k, IsEpsNet (convexHull ℝ A) (εΛ k) (Λ k))
    (hΓ : ∀ k, IsEpsNet A (εΓ k) (Γ k)) (N : ℕ) :
    Tendsto (fun k ↦ mipUpperVal f (fun _ _ e ↦ L * e) (Λ k) (Γ k) (εΛ k) N) atTop
      (𝓝 (maxPolarization f A N)) :=
  tendsto_mipUpperVal_maxPolarization hf hAne hAcpt
    (isControlFamily_lipschitz A hL hlip) (uniformControlAtZero_lipschitz A hL)
    hεΛ hεΓ hΛ hΓ N

/-- For any tolerance $\eta > 0$, there exist finite $\varepsilon$-nets $\Lambda$ of
$\mathrm{conv}(A)$ and $\Gamma$ of $A$ such that the canonical-control lower- and upper-bound
MIPs bracket $\mathcal{P}_f(A)$ within $\eta$ on both sides. -/
theorem exists_tight_mip_bounds (hf : IsRadialKernel f) (hAne : A.Nonempty) (hAcpt : IsCompact A)
    (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (εΛ εΓ : ℝ) (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))),
      0 < εΛ ∧ 0 < εΓ ∧
      IsEpsNet (convexHull ℝ A) εΛ Λ ∧
      IsEpsNet A εΓ Γ ∧
      maxPolarization f A N - η ≤ mipLowerVal f (canonicalControl f) Λ Γ εΓ N ∧
      mipLowerVal f (canonicalControl f) Λ Γ εΓ N ≤ maxPolarization f A N ∧
      maxPolarization f A N ≤ mipUpperVal f (canonicalControl f) Λ Γ εΛ N ∧
      mipUpperVal f (canonicalControl f) Λ Γ εΛ N ≤ maxPolarization f A N + η := by
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hεpos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hεtend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAcpt_conv : IsCompact (convexHull ℝ A) := hAcpt.convexHull
  choose Λ hΛ using fun k ↦ exists_isEpsNet hAcpt_conv (hεpos k)
  choose Γ hΓ using fun k ↦ exists_isEpsNet hAcpt (hεpos k)
  have hg := isControlFamily_canonicalControl (n := n) hf.continuousOn hf.antitoneOn A
  have hunif := uniformControlAtZero_canonicalControl hf.continuousOn hf.antitoneOn hAne hAcpt
  have hlow := tendsto_mipLowerVal_maxPolarization hf hAne hAcpt hg hunif hεtend hεtend hΛ hΓ N
  have hup := tendsto_mipUpperVal_maxPolarization hf hAne hAcpt hg hunif hεtend hεtend hΛ hΓ N
  obtain ⟨k, hkl, hku⟩ := (((Metric.tendsto_nhds.1 hlow) η hη).and
    ((Metric.tendsto_nhds.1 hup) η hη)).exists
  have hhier := mip_hierarchy hf hAne hAcpt hg (hεpos k) (hεpos k) (hΛ k) (hΓ k) N
  rw [Real.dist_eq, abs_lt] at hkl hku
  exact ⟨ε k, ε k, Λ k, Γ k, hεpos k, hεpos k, hΛ k, hΓ k,
    by linarith, hhier.1.trans hhier.2.1, hhier.2.2.1.trans hhier.2.2.2, by linarith⟩

end FullConvergence

end Papers.arxiv_2303_10101
