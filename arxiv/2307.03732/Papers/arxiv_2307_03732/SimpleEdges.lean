module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import Papers.arxiv_2307_03732.DegreeConcentration
public import Papers.arxiv_2307_03732.ArrivalConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries

/-!
# Expected-Time Degree Tail, Pair-Edge Expectations, and Simple-Edge Count Bound

Formalizes the unconditional degree upper tail (Lemma 7.2), pair-edge multiplicity expectation
bound (Lemma 7.3), and the sharp repaired $C(f, \delta)\, t^{1 - \gamma + \delta}$ (and
asymptotic $t^{1 - \gamma + \delta}$) expected simple-edge count bound (Theorem 8) from Alves,
Ribeiro, and Sanchis (*Clustering and Cliques in P.A random graphs with edge insertion*,
`arXiv:2307.03732v1`).

## Main declarations

- `Papers.«arxiv-2307.03732».exists_paMeasure_real_exists_vertexDegree_ge_paPsi_le`:
  Lemma 7.2 (`\label{lemma:upperbounddeg2}`), all-time vertex-degree upper tail normalized by
  $\psi(i) = \phi(F^{-1}(i))$.
- `Papers.«arxiv-2307.03732».exists_integral_pairEdgeCount_le`:
  Lemma 7.3 (`\label{lemma:expeijt}`), upper bound on $\mathbb{E}[e_s^{ij}]$ for $1 \le s \le t$
  and $\log^2 t < i < j$ with unit constant $C_3 = 1$.
- `Papers.«arxiv-2307.03732».exists_integral_simpleEdgeCount_le` and
  `Papers.«arxiv-2307.03732».eventually_integral_simpleEdgeCount_le`:
  repaired Theorem 8 (`\label{thm:edgesghat}`), giving
  $\mathbb{E}[|E(\widehat{G}_t(f))|] \le C(f, \delta)\, t^{1 - \gamma + \delta}$ for all
  $t \ge 1$ and $\le t^{1 - \gamma + \delta}$ eventually as $t \to \infty$.

## Source correspondence

Corresponds to `{edgesghat,triangles}.tex` (`arXiv:2307.03732v1`):
- `edgesghat.tex:234-241` (`\label{lemma:upperbounddeg2}`):
  `exists_paMeasure_real_exists_vertexDegree_ge_paPsi_le`.
- `edgesghat.tex:281-285` (`\label{lemma:expeijt}`):
  `exists_integral_pairEdgeCount_le`.
- `triangles.tex:5-8` (`\label{thm:edgesghat}`):
  `exists_integral_simpleEdgeCount_le` and `eventually_integral_simpleEdgeCount_le`.

## Formalization notes

In `triangles.tex:5-8` (`\label{thm:edgesghat}`, `arXiv:2307.03732v1`), Theorem 8 states that the
constant $C$ in $\mathbb{E}[|E(\widehat{G}_t(f))|] \le C\, t^{1 - \gamma + \delta}$ depends on
$\gamma$ and $\delta$ only, whereas $C$ depends on $f$ and $\delta$; this module formalizes the
sharp $f, \delta$-dependent bound (and the asymptotic $C = 1$ version). See
`Papers/arxiv-2307.03732/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_03732

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph MeasureTheory ProbabilityTheory Topology

/-! ### 1. Unconditional Upper Tail on Vertex Degrees (Lemma 7.2) -/

private lemma paPhi_mono_of_le {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) : paPhi f a ≤ paPhi f b :=
  (eq_or_lt_of_le hab).elim (· ▸ le_rfl) fun h ↦
    (hf.strictMonoOn_paPhi (mem_Ici.mpr ha) (mem_Ici.mpr (ha.trans hab)) h).le

private lemma measurableSet_arrivalTimeNat_eq_all (f : ℝ → ℝ) (i n : ℕ) :
    MeasurableSet {ω : PASample | arrivalTimeNat f i ω = n} :=
  (measurable_arrivalTimeNat f i) (measurableSet_singleton n)

private lemma paPsi_pos {f : ℝ → ℝ} (hf : IsEdgeStepFun f) (i : ℕ) : 0 < paPsi f i := by
  rw [paPsi_def]; exact hf.paPhi_pos _

/-- **Lemma 7.2 (`\label{lemma:upperbounddeg2}`)**: for `IsRVEdgeStep f γ` (`γ < 1`), there
exists `C_f > 0` such that for all `i ≥ 1` and `α > 1`,
`ℙ(∃ s, α * (φ(s) / ψ(i)) ≤ D_s(i)) ≤ C_f⁻¹ * (exp(-C_f * ((α - 1) / α) * i) + exp(-C_f * α))`. -/
theorem exists_paMeasure_real_exists_vertexDegree_ge_paPsi_le {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) :
    ∃ C_f > 0, ∀ {i : ℕ}, 1 ≤ i → ∀ {α : ℝ}, 1 < α →
      paMeasure.real {ω : PASample |
        ∃ s : ℕ, α * (paPhi f s / paPsi f i) ≤ (vertexDegree f s i ω : ℝ)} ≤
        C_f⁻¹ * (Real.exp (-C_f * ((α - 1) / α) * (i : ℝ)) + Real.exp (-C_f * α)) := by
  obtain ⟨C₁, hC₁, hdeg⟩ := measureReal_exists_vertexDegree_ge_inter_arrival hf.1.1
  obtain ⟨C₂, hC₂, harr⟩ := exists_arrivalTimeNat_le_bound hf hγ1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_le : 1 - γ ≤ 1 := by linarith [hf.index_nonneg]
  let C_f : ℝ := min (1 / 100) (min (C₁ / 2) (C₂ * (1 - γ) / 4))
  have hCf_pos : 0 < C_f := lt_min (by norm_num) (lt_min (half_pos hC₁) (by positivity))
  refine ⟨C_f, hCf_pos, fun {i} hi {α} hα ↦ ?_⟩
  let S : Set PASample :=
    {ω | ∃ s : ℕ, α * (paPhi f s / paPsi f i) ≤ (vertexDegree f s i ω : ℝ)}
  by_cases hα100 : α ≤ 100
  · have hCf_100 : C_f ≤ 1 / 100 := min_le_left _ _
    have hinv_ge : (100 : ℝ) ≤ C_f⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hCf_pos]; linarith
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-C_f * α) :=
      Real.exp_le_exp.mpr (by nlinarith [hα.le])
    have hterm2 : 1 ≤ C_f⁻¹ * Real.exp (-C_f * α) := by
      have := Real.exp_neg_one_gt_d9
      nlinarith
    have hterm1 : 0 ≤ C_f⁻¹ * Real.exp (-C_f * ((α - 1) / α) * (i : ℝ)) := by positivity
    rw [mul_add]
    exact measureReal_le_one.trans (by linarith)
  · have hα_gt : 100 < α := lt_of_not_ge hα100
    let N : ℕ := expectedVertexInvNat f i
    have hN1 : 1 ≤ N := hf.one_le_expectedVertexInvNat hγ1 i
    let M : ℕ := ⌈(1 / 2 : ℝ) * (N : ℝ)⌉₊
    have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    let E₀ : Set PASample := {ω | arrivalTimeNat f i ω = 0}
    let E₁ : Set PASample := {ω | 1 ≤ arrivalTimeNat f i ω ∧ arrivalTimeNat f i ω < M}
    let B (n : ℕ) : Set PASample := S ∩ {ω | arrivalTimeNat f i ω = n}
    have hsub : S ⊆ E₀ ∪ (E₁ ∪ ⋃ n ∈ Set.Ici M, B n) := fun ω hω ↦ by
      rcases Nat.eq_zero_or_pos (arrivalTimeNat f i ω) with h0 | hpos
      · exact Or.inl h0
      · rcases lt_or_ge (arrivalTimeNat f i ω) M with hlt | hge
        · exact Or.inr (Or.inl ⟨hpos, hlt⟩)
        · exact Or.inr (Or.inr (mem_biUnion hge ⟨hω, rfl⟩))
    have hsplit : paMeasure.real S ≤
        paMeasure.real E₀ + paMeasure.real E₁ + paMeasure.real (⋃ n ∈ Set.Ici M, B n) := by
      refine (measureReal_mono hsub).trans ?_
      have h1 := measureReal_union_le E₀ (E₁ ∪ ⋃ n ∈ Set.Ici M, B n) (μ := paMeasure)
      have h2 := measureReal_union_le E₁ (⋃ n ∈ Set.Ici M, B n) (μ := paMeasure)
      linarith
    have hE₀ : paMeasure.real E₀ = 0 := by
      rw [measureReal_def, paMeasure_arrivalTimeNat_eq_zero hf hγ1 hi, ENNReal.toReal_zero]
    have hE₁ : paMeasure.real E₁ ≤ C_f⁻¹ * Real.exp (-C_f * ((α - 1) / α) * (i : ℝ)) := by
      have hE₁_sub : E₁ ⊆
          {ω : PASample | (arrivalTimeNat f i ω : ℝ) ≤ (1 - 1 / 2) * expectedVertexInv f (i : ℝ)} :=
        fun ω ⟨_, hlt⟩ ↦ by
          rw [hf.expectedVertexInv_natCast hγ1 i]
          exact ((Nat.lt_ceil.mp hlt).le).trans_eq (by ring)
      have hbd := (measureReal_mono hE₁_sub).trans (harr i hi (1 / 2) (by norm_num))
      have hCf_C₂ : C_f ≤ C₂ * (1 - γ) / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have hCf_le_C₂ : C_f ≤ C₂ := hCf_C₂.trans (by nlinarith)
      have hratio_lt : (α - 1) / α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hexp : Real.exp (-C₂ * (1 - γ) * (1 / 2) ^ 2 * (i : ℝ)) ≤
          Real.exp (-C_f * ((α - 1) / α) * (i : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul : C_f * ((α - 1) / α) ≤ C₂ * (1 - γ) / 4 :=
          (mul_le_of_le_one_right hCf_pos.le hratio_lt.le).trans hCf_C₂
        nlinarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i]
      exact hbd.trans (mul_le_mul (inv_anti₀ hCf_pos hCf_le_C₂) hexp (Real.exp_pos _).le
        (inv_nonneg.mpr hCf_pos.le))
    have htail : paMeasure.real (⋃ n ∈ Set.Ici M, B n) ≤ C_f⁻¹ * Real.exp (-C_f * α) := by
      have hphi_M : paPhi f N / paPhi f M ≤ 2 := by
        have h := hf.1.1.paPhi_div_paPhi_ceil_le hN1 (δ := 1 / 2) ⟨by norm_num, by norm_num⟩
        norm_num at h
        exact h
      have hterm : ∀ n ∈ Set.Ici M, paMeasure.real (B n) ≤
          C₁⁻¹ * Real.exp (-C₁ * (α / 2)) * paMeasure.real {ω | arrivalTimeNat f i ω = n} := by
        intro n hnM
        have hn1 : 1 ≤ n := hM1.trans (mem_Ici.mp hnM)
        have hphi_n : paPhi f N / paPhi f n ≤ 2 :=
          (div_le_div_of_nonneg_left (hf.1.1.paPhi_pos N).le (hf.1.1.paPhi_pos M)
            (paPhi_mono_of_le hf.1.1 hM1 hnM)).trans hphi_M
        have hBn_sub : B n ⊆
            {ω : PASample | ∃ s : ℕ,
              (α / 2) * (paPhi f s / paPhi f n) ≤ (vertexDegree f s i ω : ℝ)} ∩
            {ω | arrivalTimeNat f i ω = n} := by
          rintro ω ⟨⟨s, hs⟩, hτ⟩
          refine ⟨⟨s, ?_⟩, hτ⟩
          have hpn := hf.1.1.paPhi_pos n
          have hpN := hf.1.1.paPhi_pos N
          have hratio : (1 / 2 : ℝ) * (paPhi f s / paPhi f n) ≤ paPhi f s / paPsi f i := by
            rw [hf.paPsi_eq_paPhi_expectedVertexInvNat hγ1 i]
            have hle : paPhi f N ≤ 2 * paPhi f n := (div_le_iff₀ hpn).mp hphi_n
            rw [show (1 / 2 : ℝ) * (paPhi f s / paPhi f n) = paPhi f s * (2 * paPhi f n)⁻¹ by
              ring, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (hf.1.1.paPhi_pos s).le
            exact (inv_le_inv₀ (by positivity) hpN).mpr hle
          exact (mul_le_mul_of_nonneg_left hratio (by linarith)).trans_eq' (by ring) |>.trans hs
        exact (measureReal_mono hBn_sub).trans (hdeg hi hn1 (by linarith))
      have hpw : Pairwise fun a b ↦ Disjoint
          {ω : PASample | arrivalTimeNat f i ω = a} {ω : PASample | arrivalTimeNat f i ω = b} :=
        fun a b hab ↦ Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.symm.trans hb)
      have hENN : paMeasure (⋃ n ∈ Set.Ici M, B n) ≤
          ENNReal.ofReal (C₁⁻¹ * Real.exp (-C₁ * (α / 2))) :=
        calc paMeasure (⋃ n ∈ Set.Ici M, B n)
            ≤ ∑' n : Set.Ici M, paMeasure (B n) := measure_biUnion_le _ (Set.to_countable _) _
          _ ≤ ∑' n : Set.Ici M, ENNReal.ofReal (C₁⁻¹ * Real.exp (-C₁ * (α / 2))) *
                paMeasure {ω | arrivalTimeNat f i ω = n.1} := tsum_le_tsum fun ⟨n, hn⟩ ↦ by
                  have hle := ENNReal.ofReal_le_ofReal (hterm n hn)
                  rwa [ofReal_measureReal, ENNReal.ofReal_mul (by positivity),
                    ofReal_measureReal] at hle
          _ = ENNReal.ofReal (C₁⁻¹ * Real.exp (-C₁ * (α / 2))) *
                ∑' n : Set.Ici M, paMeasure {ω | arrivalTimeNat f i ω = n.1} :=
              ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal (C₁⁻¹ * Real.exp (-C₁ * (α / 2))) *
                ∑' n : ℕ, paMeasure {ω | arrivalTimeNat f i ω = n} :=
              mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_injective Subtype.val_injective
                (fun n : ℕ ↦ paMeasure {ω | arrivalTimeNat f i ω = n})) bot_le
          _ = ENNReal.ofReal (C₁⁻¹ * Real.exp (-C₁ * (α / 2))) := by
              rw [← measure_iUnion hpw (measurableSet_arrivalTimeNat_eq_all f i),
                show (⋃ n : ℕ, {ω | arrivalTimeNat f i ω = n}) = Set.univ by ext ω; simp,
                measure_univ, mul_one]
      have hreal : paMeasure.real (⋃ n ∈ Set.Ici M, B n) ≤ C₁⁻¹ * Real.exp (-C₁ * (α / 2)) := by
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
        rw [measureReal_def]
        rwa [ENNReal.toReal_ofReal (by positivity)] at htr
      have hCf_C₁ : C_f ≤ C₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hCf_le_C₁ : C_f ≤ C₁ := hCf_C₁.trans (by linarith)
      have hexp : Real.exp (-C₁ * (α / 2)) ≤ Real.exp (-C_f * α) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact hreal.trans (mul_le_mul (inv_anti₀ hCf_pos hCf_le_C₁) hexp (Real.exp_pos _).le
        (inv_nonneg.mpr hCf_pos.le))
    rw [mul_add]
    exact hsplit.trans (by rw [hE₀, zero_add]; exact add_le_add hE₁ htail)

/-! ### 2. Pair-Edge Multiplicity Expectation Bound (Lemma 7.3) -/

private lemma measurable_pairEdgeCount (f : ℝ → ℝ) (s i j : ℕ) :
    Measurable (pairEdgeCount f s i j) :=
  (measurable_pairEdgeCount_paFiltration f s i j).mono (paFiltration.le s) le_rfl

private lemma integrable_pairEdgeCount (f : ℝ → ℝ) (s i j : ℕ) :
    Integrable (fun ω ↦ (pairEdgeCount f s i j ω : ℝ)) paMeasure :=
  Integrable.of_bound
    ((measurable_from_top.comp (measurable_pairEdgeCount f s i j)).aestronglyMeasurable)
    ((max 1 s : ℕ) : ℝ) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast pairEdgeCount_le_max f s i j ω)

private lemma pairEdgeCount_eq_zero_of_not_arrival_Icc {f : ℝ → ℝ} {s i j : ℕ} (hs : 1 ≤ s)
    (hj2 : 2 ≤ j) {ω : PASample}
    (hnot : ¬ (2 ≤ arrivalTimeNat f j ω ∧ arrivalTimeNat f j ω ≤ s)) :
    pairEdgeCount f s i j ω = 0 := by
  rw [pairEdgeCount_def, ite_eq_right_iff]
  rintro ⟨_, _, hj1, hjs⟩
  have hle := (arrivalTimeNat_le_iff f hj1 hs ω).mpr hjs
  rcases eq_or_lt_of_le hle.1 with h1 | h2
  · have := (arrivalTimeNat_le_iff f hj1 le_rfl ω).mp ⟨hle.1, h1.symm.le⟩
    rw [vertexCount_one] at this; omega
  · exact (hnot ⟨h2, hle.2⟩).elim

private lemma setIntegral_split_mem {g : PASample → ℝ} (hg : Integrable g paMeasure)
    {T A : Set PASample} (hT : MeasurableSet T) (hA : MeasurableSet A) :
    ∫ ω in T, g ω ∂paMeasure =
      (∫ ω in T ∩ A, g ω ∂paMeasure) + (∫ ω in T \ A, g ω ∂paMeasure) := by
  have h1 : IntegrableOn g (T ∩ A) paMeasure := hg.integrableOn
  have h2 : IntegrableOn g (T \ A) paMeasure := hg.integrableOn
  rw [← setIntegral_union (Set.disjoint_sdiff_inter.symm) (hT.diff hA) h1 h2,
    Set.inter_union_sdiff]

private lemma setIntegral_le_mul_measureReal {g : PASample → ℝ} (hg : Integrable g paMeasure)
    {E : Set PASample} (hE : MeasurableSet E) {C : ℝ} (hbd : ∀ ω ∈ E, g ω ≤ C) :
    ∫ ω in E, g ω ∂paMeasure ≤ C * paMeasure.real E := by
  calc ∫ ω in E, g ω ∂paMeasure
      ≤ ∫ _ in E, C ∂paMeasure :=
        setIntegral_mono_on hg.integrableOn (integrable_const C).integrableOn hE hbd
    _ = C * paMeasure.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **Lemma 7.3 (`\label{lemma:expeijt}`)**: for `IsRVEdgeStep f γ` (`γ < 1`), there exist
`C₁, C₂ > 0` depending only on `f` such that for all `1 ≤ s ≤ t` and `(log t)^2 < i < j`,
`𝔼[e_s^{ij}] ≤ C₁ s^2 exp(-C₂ (log t)^2) + (log t)^2 / (2 ψ(i)) + (log t)^4 s / (ψ(i) ψ(j))`. -/
theorem exists_integral_pairEdgeCount_le {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {s t i j : ℕ}, 1 ≤ s → s ≤ t →
      (Real.log (t : ℝ)) ^ 2 < (i : ℝ) → i < j →
        ∫ ω, (pairEdgeCount f s i j ω : ℝ) ∂paMeasure ≤
          C₁ * (s : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2) +
            (Real.log (t : ℝ)) ^ 2 / (2 * paPsi f i) +
            (Real.log (t : ℝ)) ^ 4 * (s : ℝ) / (paPsi f i * paPsi f j) := by
  obtain ⟨C_f, hCf_pos, hdeg⟩ := exists_paMeasure_real_exists_vertexDegree_ge_paPsi_le hf hγ1
  let C₂ : ℝ := C_f / 6
  have hC₂_pos : 0 < C₂ := by positivity
  let C₁ : ℝ := max (Real.exp C₂) (6 * C_f⁻¹)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun {s t i j} hs hst hlogi hij ↦ ?_⟩
  have hψi : 0 < paPsi f i := paPsi_pos hf.1.1 i
  have hψj : 0 < paPsi f j := paPsi_pos hf.1.1 j
  have ht1 : 1 ≤ t := hs.trans hst
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht1)
  by_cases ht2 : t ≤ 2
  · have hlog_sq_le : (Real.log (t : ℝ)) ^ 2 ≤ 1 := by
      have hlt2 : Real.log (t : ℝ) ≤ Real.log 2 :=
        Real.log_le_log (by exact_mod_cast ht1) (by exact_mod_cast ht2)
      have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      nlinarith
    have hexp_ge : Real.exp (-C₂) ≤ Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hint_le : ∫ ω, (pairEdgeCount f s i j ω : ℝ) ∂paMeasure ≤ (s : ℝ) := by
      calc ∫ ω, (pairEdgeCount f s i j ω : ℝ) ∂paMeasure
          ≤ ∫ _ : PASample, (s : ℝ) ∂paMeasure :=
            integral_mono (integrable_pairEdgeCount f s i j) (integrable_const _) fun ω ↦ by
              have := pairEdgeCount_le_max f s i j ω; rw [max_eq_right hs] at this
              exact_mod_cast this
        _ = (s : ℝ) := by rw [integral_const, probReal_univ, one_smul]
    have hs_sq : (s : ℝ) ≤ (s : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    have hmain : (s : ℝ) ≤ C₁ * (s : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2) := by
      calc (s : ℝ) ≤ (s : ℝ) ^ 2 := hs_sq
        _ = Real.exp C₂ * (s : ℝ) ^ 2 * Real.exp (-C₂) := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos C₂).ne']
        _ ≤ C₁ * (s : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2) := by
            gcongr; exact le_max_left _ _
    have ht2_nn : 0 ≤ (Real.log (t : ℝ)) ^ 2 / (2 * paPsi f i) := by positivity
    have ht3_nn : 0 ≤ (Real.log (t : ℝ)) ^ 4 * (s : ℝ) / (paPsi f i * paPsi f j) := by positivity
    linarith
  · have ht3 : 3 ≤ t := by omega
    have hi1 : 1 ≤ i := by
      have h0 : 0 < (i : ℝ) := (sq_nonneg _).trans_lt hlogi
      exact_mod_cast Nat.pos_of_ne_zero fun hi0 ↦ by simp [hi0] at h0
    have hj2 : 2 ≤ j := by omega
    let α : ℝ := (Real.log (t : ℝ)) ^ 2
    have hlog3 : (1.0986 : ℝ) < Real.log (t : ℝ) :=
      (by norm_num : (1.0986 : ℝ) < 1.0986122885).trans <| Real.log_three_gt_d9.trans_le
        (Real.log_le_log (by norm_num) (by exact_mod_cast ht3))
    have hα_gt : 6 / 5 < α := by dsimp only [α]; nlinarith
    have hα1 : 1 < α := by linarith
    have hratio : 1 / 6 ≤ (α - 1) / α := by
      rw [le_div_iff₀ (by linarith)]; linarith
    let Gi (r : ℕ) : Set PASample :=
      {ω | ∀ u ≤ r, (vertexDegree f u i ω : ℝ) < α * (paPhi f u / paPsi f i)}
    let Gj (r : ℕ) : Set PASample :=
      {ω | ∀ u ≤ r, (vertexDegree f u j ω : ℝ) < α * (paPhi f u / paPsi f j)}
    have hm_Gi_filt : ∀ r : ℕ, MeasurableSet[paFiltration r] (Gi r) := fun r ↦ by
      rw [show Gi r = ⋂ u ∈ Finset.range (r + 1),
          {ω | (vertexDegree f u i ω : ℝ) < α * (paPhi f u / paPsi f i)} by
        ext ω; simp only [Gi, mem_ofPred_eq, mem_iInter, Finset.mem_range]
        exact ⟨fun h u hu ↦ h u (Nat.lt_succ_iff.mp hu), fun h u hu ↦ h u (Nat.lt_succ_of_le hu)⟩]
      refine Finset.measurableSet_biInter _ fun u hu ↦ paFiltration.mono
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)) _ ?_
      let : MeasurableSpace PASample := paFiltration u
      exact measurableSet_lt (measurable_from_top.comp (measurable_vertexDegree_paFiltration f u i))
        measurable_const
    have hm_Gj_filt : ∀ r : ℕ, MeasurableSet[paFiltration r] (Gj r) := fun r ↦ by
      rw [show Gj r = ⋂ u ∈ Finset.range (r + 1),
          {ω | (vertexDegree f u j ω : ℝ) < α * (paPhi f u / paPsi f j)} by
        ext ω; simp only [Gj, mem_ofPred_eq, mem_iInter, Finset.mem_range]
        exact ⟨fun h u hu ↦ h u (Nat.lt_succ_iff.mp hu), fun h u hu ↦ h u (Nat.lt_succ_of_le hu)⟩]
      refine Finset.measurableSet_biInter _ fun u hu ↦ paFiltration.mono
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)) _ ?_
      let : MeasurableSpace PASample := paFiltration u
      exact measurableSet_lt (measurable_from_top.comp (measurable_vertexDegree_paFiltration f u j))
        measurable_const
    have hm_Gi : ∀ r : ℕ, MeasurableSet (Gi r) := fun r ↦ paFiltration.le r _ (hm_Gi_filt r)
    have hm_Gj : ∀ r : ℕ, MeasurableSet (Gj r) := fun r ↦ paFiltration.le r _ (hm_Gj_filt r)
    have hprob_tail : ∀ {k : ℕ}, 1 ≤ k → α < (k : ℝ) →
        paMeasure.real {ω : PASample |
          ∃ u : ℕ, α * (paPhi f u / paPsi f k) ≤ (vertexDegree f u k ω : ℝ)} ≤
          2 * C_f⁻¹ * Real.exp (-C₂ * α) := fun {k} hk hαk ↦ by
      have h1 := hdeg hk hα1
      have he1 : Real.exp (-C_f * ((α - 1) / α) * (k : ℝ)) ≤ Real.exp (-C₂ * α) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul : C_f * ((α - 1) / α) * (k : ℝ) ≥ C_f * (1 / 6) * α := by
          have : C_f * (1 / 6) ≤ C_f * ((α - 1) / α) :=
            mul_le_mul_of_nonneg_left hratio hCf_pos.le
          exact mul_le_mul this hαk.le (by positivity) (by positivity)
        dsimp only [C₂]; linarith
      have he2 : Real.exp (-C_f * α) ≤ Real.exp (-C₂ * α) :=
        Real.exp_le_exp.mpr (by dsimp only [C₂]; nlinarith)
      linarith [mul_le_mul_of_nonneg_left (add_le_add he1 he2) (inv_nonneg.mpr hCf_pos.le)]
    have hGi_comp : ∀ r : ℕ, paMeasure.real (Gi r)ᶜ ≤ 2 * C_f⁻¹ * Real.exp (-C₂ * α) := fun r ↦ by
      refine (measureReal_mono fun ω hω ↦ ?_).trans (hprob_tail (k := i) hi1 hlogi)
      simp only [Gi, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hω
      obtain ⟨u, _, hu⟩ := hω; exact ⟨u, hu⟩
    have hGj_comp : ∀ r : ℕ, paMeasure.real (Gj r)ᶜ ≤ 2 * C_f⁻¹ * Real.exp (-C₂ * α) := fun r ↦ by
      refine (measureReal_mono fun ω hω ↦ ?_).trans
        (hprob_tail (k := j) (by omega) (hlogi.trans (Nat.cast_lt.mpr hij)))
      simp only [Gj, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hω
      obtain ⟨u, _, hu⟩ := hω; exact ⟨u, hu⟩
    let T (tj : ℕ) : Set PASample := {ω | arrivalTimeNat f j ω = tj}
    have hm_T : ∀ tj : ℕ, MeasurableSet (T tj) := measurableSet_arrivalTimeNat_eq_all f j
    have hdec_pt : ∀ ω, (pairEdgeCount f s i j ω : ℝ) =
        ∑ tj ∈ Finset.Icc 2 s,
          (T tj).indicator (fun ω' ↦ (pairEdgeCount f s i j ω' : ℝ)) ω := fun ω ↦ by
      by_cases hτ : 2 ≤ arrivalTimeNat f j ω ∧ arrivalTimeNat f j ω ≤ s
      · have hmem : arrivalTimeNat f j ω ∈ Finset.Icc 2 s := Finset.mem_Icc.mpr hτ
        rw [Finset.sum_congr rfl fun tj _ ↦ (by
          by_cases h : tj = arrivalTimeNat f j ω
          · have hmω : ω ∈ T tj := h.symm
            rw [Set.indicator_of_mem hmω, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
          · have hnmω : ω ∉ T tj := fun hc ↦ h hc.symm
            rw [Set.indicator_of_notMem hnmω, ite_eq_right_iff.mpr fun hc ↦ absurd hc h] :
            (T tj).indicator (fun ω' ↦ (pairEdgeCount f s i j ω' : ℝ)) ω =
              if tj = arrivalTimeNat f j ω then (pairEdgeCount f s i j ω : ℝ) else 0),
          Finset.sum_ite_eq' (Finset.Icc 2 s) (arrivalTimeNat f j ω),
          ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
      · rw [pairEdgeCount_eq_zero_of_not_arrival_Icc hs hj2 hτ, Nat.cast_zero,
          Finset.sum_eq_zero fun tj htj ↦ ?_]
        rw [Set.indicator_of_notMem fun hmem ↦ by
          rw [mem_ofPred_eq] at hmem; rw [hmem] at hτ; exact hτ (Finset.mem_Icc.mp htj)]
    have hint_part : ∫ ω, (pairEdgeCount f s i j ω : ℝ) ∂paMeasure =
        ∑ tj ∈ Finset.Icc 2 s, ∫ ω in T tj, (pairEdgeCount f s i j ω : ℝ) ∂paMeasure := by
      conv_lhs => rw [show (fun ω ↦ (pairEdgeCount f s i j ω : ℝ)) = fun ω ↦
          ∑ tj ∈ Finset.Icc 2 s, (T tj).indicator (fun ω' ↦ (pairEdgeCount f s i j ω' : ℝ)) ω
        from funext hdec_pt]
      rw [integral_finsetSum _ fun tj _ ↦ (integrable_pairEdgeCount f s i j).indicator (hm_T tj)]
      exact Finset.sum_congr rfl fun tj _ ↦ integral_indicator (hm_T tj)
    have htele_sum : ∀ tj ∈ Finset.Icc 2 s,
        ∫ ω in T tj, (pairEdgeCount f s i j ω : ℝ) ∂paMeasure ≤
          (2 * C_f⁻¹ * (s : ℝ) * Real.exp (-C₂ * α) + α / (2 * paPsi f i) * paMeasure.real (T tj)) +
          ∑ _r ∈ Finset.Ico tj s,
            (4 * C_f⁻¹ * Real.exp (-C₂ * α) +
              α ^ 2 / (2 * (paPsi f i * paPsi f j)) * paMeasure.real (T tj)) := by
      intro tj htj
      obtain ⟨htj2, htjs⟩ := Finset.mem_Icc.mp htj
      have htele_pt : ∀ ω, (pairEdgeCount f s i j ω : ℝ) = (pairEdgeCount f tj i j ω : ℝ) +
          ∑ r ∈ Finset.Ico tj s,
            ((pairEdgeCount f (r + 1) i j ω : ℝ) - (pairEdgeCount f r i j ω : ℝ)) := fun ω ↦ by
        have h := Finset.sum_Ico_sub (fun r ↦ (pairEdgeCount f r i j ω : ℝ)) htjs
        linarith
      conv_lhs => rw [show (fun ω ↦ (pairEdgeCount f s i j ω : ℝ)) = fun ω ↦
          (pairEdgeCount f tj i j ω : ℝ) + ∑ r ∈ Finset.Ico tj s,
            ((pairEdgeCount f (r + 1) i j ω : ℝ) - (pairEdgeCount f r i j ω : ℝ)) from
          funext htele_pt]
      have hint_diff : ∀ r ∈ Finset.Ico tj s, IntegrableOn
          (fun ω ↦ (pairEdgeCount f (r + 1) i j ω : ℝ) - (pairEdgeCount f r i j ω : ℝ))
          (T tj) paMeasure := fun r _ ↦
        ((integrable_pairEdgeCount f (r + 1) i j).sub
          (integrable_pairEdgeCount f r i j)).integrableOn
      rw [integral_add (integrable_pairEdgeCount f tj i j).integrableOn
        (integrable_finsetSum _ hint_diff), integral_finsetSum _ hint_diff]
      have hbirth : ∫ ω in T tj, (pairEdgeCount f tj i j ω : ℝ) ∂paMeasure ≤
          2 * C_f⁻¹ * (s : ℝ) * Real.exp (-C₂ * α) +
            α / (2 * paPsi f i) * paMeasure.real (T tj) := by
        rw [setIntegral_split_mem (integrable_pairEdgeCount f tj i j) (hm_T tj) (hm_Gi (tj - 1))]
        have hgood : ∫ ω in T tj ∩ Gi (tj - 1), (pairEdgeCount f tj i j ω : ℝ) ∂paMeasure ≤
            α / (2 * paPsi f i) * paMeasure.real (T tj) := by
          rw [setIntegral_pairEdgeCount_birth hf.1.1 hi1 hij htj2 (hm_Gi_filt (tj - 1))]
          have hbd : ∀ ω ∈ T tj ∩ Gi (tj - 1),
              (vertexDegree f (tj - 1) i ω : ℝ) / (2 * ((tj - 1 : ℕ) : ℝ)) ≤
                α / (2 * paPsi f i) := fun ω ⟨_, hGiω⟩ ↦ by
            have htj1_pos : (0 : ℝ) < (tj - 1 : ℕ) := by exact_mod_cast (by omega : 0 < tj - 1)
            have hdeg_lt := hGiω (tj - 1) le_rfl
            have hphi_le : paPhi f (tj - 1) ≤ ((tj - 1 : ℕ) : ℝ) :=
              hf.1.1.paPhi_le_natCast (by omega)
            calc (vertexDegree f (tj - 1) i ω : ℝ) / (2 * ((tj - 1 : ℕ) : ℝ))
                ≤ (α * (paPhi f (tj - 1) / paPsi f i)) / (2 * ((tj - 1 : ℕ) : ℝ)) :=
                  div_le_div_of_nonneg_right hdeg_lt.le (by positivity)
              _ ≤ (α * (((tj - 1 : ℕ) : ℝ) / paPsi f i)) / (2 * ((tj - 1 : ℕ) : ℝ)) := by
                  gcongr
              _ = α / (2 * paPsi f i) := by field_simp [htj1_pos.ne', hψi.ne']
          have hint_d : Integrable (fun ω ↦
              (vertexDegree f (tj - 1) i ω : ℝ) / (2 * ((tj - 1 : ℕ) : ℝ))) paMeasure :=
            Integrable.of_bound (((measurable_from_top.comp
              ((measurable_vertexDegree_paFiltration f (tj - 1) i).mono
                (paFiltration.le (tj - 1)) le_rfl)).div_const _).aestronglyMeasurable)
              ((2 * max 1 (tj - 1) : ℕ) : ℝ) (.of_forall fun ω ↦ by
                have hden : (1 : ℝ) ≤ 2 * ((tj - 1 : ℕ) : ℝ) := by
                  have : (1 : ℝ) ≤ ((tj - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ tj - 1)
                  linarith
                rw [Real.norm_of_nonneg (by positivity)]
                exact (div_le_self (Nat.cast_nonneg _) hden).trans
                  (by exact_mod_cast vertexDegree_le_two_mul_max f (tj - 1) i ω))
          calc ∫ ω in T tj ∩ Gi (tj - 1),
                  (vertexDegree f (tj - 1) i ω : ℝ) / (2 * ((tj - 1 : ℕ) : ℝ)) ∂paMeasure
              ≤ α / (2 * paPsi f i) * paMeasure.real (T tj ∩ Gi (tj - 1)) :=
                setIntegral_le_mul_measureReal hint_d ((hm_T tj).inter (hm_Gi (tj - 1))) hbd
            _ ≤ α / (2 * paPsi f i) * paMeasure.real (T tj) :=
                mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (by positivity)
        have hbad : ∫ ω in T tj \ Gi (tj - 1), (pairEdgeCount f tj i j ω : ℝ) ∂paMeasure ≤
            2 * C_f⁻¹ * (s : ℝ) * Real.exp (-C₂ * α) := by
          have hbd : ∀ ω ∈ T tj \ Gi (tj - 1),
              (pairEdgeCount f tj i j ω : ℝ) ≤ (s : ℝ) := fun ω _ ↦ by
            have := pairEdgeCount_le_max f tj i j ω
            rw [max_eq_right (by omega : 1 ≤ tj)] at this
            exact_mod_cast this.trans htjs
          calc ∫ ω in T tj \ Gi (tj - 1), (pairEdgeCount f tj i j ω : ℝ) ∂paMeasure
              ≤ (s : ℝ) * paMeasure.real (T tj \ Gi (tj - 1)) :=
                setIntegral_le_mul_measureReal (integrable_pairEdgeCount f tj i j)
                  ((hm_T tj).diff (hm_Gi (tj - 1))) hbd
            _ ≤ (s : ℝ) * paMeasure.real (Gi (tj - 1))ᶜ :=
                mul_le_mul_of_nonneg_left (measureReal_mono fun _ h ↦ h.2) (Nat.cast_nonneg s)
            _ ≤ (s : ℝ) * (2 * C_f⁻¹ * Real.exp (-C₂ * α)) :=
                mul_le_mul_of_nonneg_left (hGi_comp (tj - 1)) (Nat.cast_nonneg s)
            _ = 2 * C_f⁻¹ * (s : ℝ) * Real.exp (-C₂ * α) := by ring
        linarith
      have hpost : ∀ r ∈ Finset.Ico tj s,
          ∫ ω in T tj, ((pairEdgeCount f (r + 1) i j ω : ℝ) - (pairEdgeCount f r i j ω : ℝ))
            ∂paMeasure ≤
            4 * C_f⁻¹ * Real.exp (-C₂ * α) +
              α ^ 2 / (2 * (paPsi f i * paPsi f j)) * paMeasure.real (T tj) := fun r hr ↦ by
        obtain ⟨htjr, hrs⟩ := Finset.mem_Ico.mp hr
        have hr1 : 1 ≤ r := by omega
        let GG : Set PASample := Gi r ∩ Gj r
        have hm_GG_filt : MeasurableSet[paFiltration r] GG := (hm_Gi_filt r).inter (hm_Gj_filt r)
        have hm_GG : MeasurableSet GG := paFiltration.le r _ hm_GG_filt
        have hint_Δ : Integrable
            (fun ω ↦ (pairEdgeCount f (r + 1) i j ω : ℝ) - (pairEdgeCount f r i j ω : ℝ))
            paMeasure :=
          (integrable_pairEdgeCount f (r + 1) i j).sub (integrable_pairEdgeCount f r i j)
        rw [setIntegral_split_mem hint_Δ (hm_T tj) hm_GG]
        have hgood : ∫ ω in T tj ∩ GG,
              ((pairEdgeCount f (r + 1) i j ω : ℝ) - (pairEdgeCount f r i j ω : ℝ)) ∂paMeasure ≤
            α ^ 2 / (2 * (paPsi f i * paPsi f j)) * paMeasure.real (T tj) := by
          rw [setIntegral_pairEdgeCount_sub_succ hf.1.1 hi1 hij htj2 htjr hm_GG_filt]
          have hf_mem := hf.1.1 (((r + 1 : ℕ) : ℝ)) (by positivity)
          have hint_prod : Integrable (fun ω ↦
              (vertexDegree f r i ω : ℝ) * (vertexDegree f r j ω : ℝ) / (2 * (r : ℝ) ^ 2))
              paMeasure :=
            Integrable.of_bound ((((measurable_from_top.comp
              ((measurable_vertexDegree_paFiltration f r i).mono (paFiltration.le r) le_rfl)).mul
              (measurable_from_top.comp ((measurable_vertexDegree_paFiltration f r j).mono
                (paFiltration.le r) le_rfl))).div_const _).aestronglyMeasurable)
              (((2 * max 1 r : ℕ) : ℝ) ^ 2) (.of_forall fun ω ↦ by
                have hden : (1 : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by
                  have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
                  nlinarith
                rw [Real.norm_of_nonneg (by positivity)]
                refine (div_le_self (by positivity) hden).trans ?_
                have hi_bd : (vertexDegree f r i ω : ℝ) ≤ ((2 * max 1 r : ℕ) : ℝ) := by
                  exact_mod_cast vertexDegree_le_two_mul_max f r i ω
                have hj_bd : (vertexDegree f r j ω : ℝ) ≤ ((2 * max 1 r : ℕ) : ℝ) := by
                  exact_mod_cast vertexDegree_le_two_mul_max f r j ω
                nlinarith)
          have hbd : ∀ ω ∈ T tj ∩ GG,
              (vertexDegree f r i ω : ℝ) * (vertexDegree f r j ω : ℝ) / (2 * (r : ℝ) ^ 2) ≤
                α ^ 2 / (2 * (paPsi f i * paPsi f j)) := fun ω ⟨_, hGiω, hGjω⟩ ↦ by
            have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
            have hphi_le : paPhi f r ≤ (r : ℝ) := hf.1.1.paPhi_le_natCast hr1
            have hdi' : (vertexDegree f r i ω : ℝ) ≤ α * ((r : ℝ) / paPsi f i) :=
              (hGiω r le_rfl).le.trans (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hphi_le hψi.le) (by positivity))
            have hdj' : (vertexDegree f r j ω : ℝ) ≤ α * ((r : ℝ) / paPsi f j) :=
              (hGjω r le_rfl).le.trans (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hphi_le hψj.le) (by positivity))
            calc (vertexDegree f r i ω : ℝ) * (vertexDegree f r j ω : ℝ) / (2 * (r : ℝ) ^ 2)
                ≤ (α * ((r : ℝ) / paPsi f i)) * (α * ((r : ℝ) / paPsi f j)) / (2 * (r : ℝ) ^ 2) :=
                  div_le_div_of_nonneg_right (mul_le_mul hdi' hdj' (Nat.cast_nonneg _)
                    (by positivity)) (by positivity)
              _ = α ^ 2 / (2 * (paPsi f i * paPsi f j)) := by
                  field_simp [hr_pos.ne', hψi.ne', hψj.ne']
          have hnonneg : 0 ≤ ∫ ω in T tj ∩ GG,
              (vertexDegree f r i ω : ℝ) * (vertexDegree f r j ω : ℝ) / (2 * (r : ℝ) ^ 2)
              ∂paMeasure := setIntegral_nonneg ((hm_T tj).inter hm_GG) fun ω _ ↦ by positivity
          calc (1 - f (((r + 1 : ℕ) : ℝ))) * ∫ ω in T tj ∩ GG,
                  (vertexDegree f r i ω : ℝ) * (vertexDegree f r j ω : ℝ) / (2 * (r : ℝ) ^ 2)
                  ∂paMeasure
              ≤ 1 * ∫ ω in T tj ∩ GG,
                  (vertexDegree f r i ω : ℝ) * (vertexDegree f r j ω : ℝ) / (2 * (r : ℝ) ^ 2)
                  ∂paMeasure := mul_le_mul_of_nonneg_right (by linarith [hf_mem.1]) hnonneg
            _ ≤ α ^ 2 / (2 * (paPsi f i * paPsi f j)) * paMeasure.real (T tj ∩ GG) := by
                rw [one_mul]
                exact setIntegral_le_mul_measureReal hint_prod ((hm_T tj).inter hm_GG) hbd
            _ ≤ α ^ 2 / (2 * (paPsi f i * paPsi f j)) * paMeasure.real (T tj) :=
                mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (by positivity)
        have hbad : ∫ ω in T tj \ GG,
              ((pairEdgeCount f (r + 1) i j ω : ℝ) - (pairEdgeCount f r i j ω : ℝ)) ∂paMeasure ≤
            4 * C_f⁻¹ * Real.exp (-C₂ * α) := by
          have hbd : ∀ ω ∈ T tj \ GG,
              (pairEdgeCount f (r + 1) i j ω : ℝ) -
                (pairEdgeCount f r i j ω : ℝ) ≤ 1 := fun ω _ ↦ by
            have hle := pairEdgeCount_mono f (Nat.le_succ r) i j ω
            have hsub := pairEdgeCount_succ_sub_le_one f hr1 i j ω
            have : (pairEdgeCount f (r + 1) i j ω : ℝ) - (pairEdgeCount f r i j ω : ℝ) =
                ((pairEdgeCount f (r + 1) i j ω - pairEdgeCount f r i j ω : ℕ) : ℝ) := by
              rw [Nat.cast_sub hle]
            rw [this]; exact_mod_cast hsub
          have hGG_c : paMeasure.real (T tj \ GG) ≤ 4 * C_f⁻¹ * Real.exp (-C₂ * α) := by
            have hsub : T tj \ GG ⊆ (Gi r)ᶜ ∪ (Gj r)ᶜ := fun ω ⟨_, hnot⟩ ↦ by
              by_cases h1 : ω ∈ Gi r
              · exact Or.inr fun h2 ↦ hnot ⟨h1, h2⟩
              · exact Or.inl h1
            exact (measureReal_mono hsub).trans
              ((measureReal_union_le (Gi r)ᶜ (Gj r)ᶜ).trans (by linarith [hGi_comp r, hGj_comp r]))
          calc ∫ ω in T tj \ GG,
                  ((pairEdgeCount f (r + 1) i j ω : ℝ) - (pairEdgeCount f r i j ω : ℝ)) ∂paMeasure
              ≤ 1 * paMeasure.real (T tj \ GG) :=
                setIntegral_le_mul_measureReal hint_Δ ((hm_T tj).diff hm_GG) hbd
            _ ≤ 4 * C_f⁻¹ * Real.exp (-C₂ * α) := by linarith
        linarith
      exact add_le_add hbirth (Finset.sum_le_sum hpost)
    have hcard_Icc : ((Finset.Icc 2 s).card : ℝ) ≤ (s : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : s + 1 - 2 ≤ s)
    have hsum_T : ∑ tj ∈ Finset.Icc 2 s, paMeasure.real (T tj) ≤ 1 := by
      have hpw : (Finset.Icc 2 s : Set ℕ).PairwiseDisjoint T := fun a _ b _ hab ↦
        Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.symm.trans hb)
      rw [← measureReal_biUnion_finset hpw fun tj _ ↦ hm_T tj]
      exact measureReal_le_one
    have hstep_sum : ∀ tj ∈ Finset.Icc 2 s,
        ∑ _r ∈ Finset.Ico tj s,
          (4 * C_f⁻¹ * Real.exp (-C₂ * α) +
            α ^ 2 / (2 * (paPsi f i * paPsi f j)) * paMeasure.real (T tj)) ≤
        4 * C_f⁻¹ * (s : ℝ) * Real.exp (-C₂ * α) +
          α ^ 2 * (s : ℝ) / (paPsi f i * paPsi f j) * paMeasure.real (T tj) := by
      intro tj htj
      obtain ⟨htj2, htjs⟩ := Finset.mem_Icc.mp htj
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hsub_le : ((s - tj : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s tj
      have h1 : ((s - tj : ℕ) : ℝ) * (4 * C_f⁻¹ * Real.exp (-C₂ * α)) ≤
          4 * C_f⁻¹ * (s : ℝ) * Real.exp (-C₂ * α) := by
        rw [show 4 * C_f⁻¹ * (s : ℝ) * Real.exp (-C₂ * α) =
            (s : ℝ) * (4 * C_f⁻¹ * Real.exp (-C₂ * α)) by ring]
        exact mul_le_mul_of_nonneg_right hsub_le (by positivity)
      have h2 : ((s - tj : ℕ) : ℝ) *
            (α ^ 2 / (2 * (paPsi f i * paPsi f j)) * paMeasure.real (T tj)) ≤
          α ^ 2 * (s : ℝ) / (paPsi f i * paPsi f j) * paMeasure.real (T tj) := by
        calc ((s - tj : ℕ) : ℝ) *
              (α ^ 2 / (2 * (paPsi f i * paPsi f j)) * paMeasure.real (T tj))
            ≤ (s : ℝ) * (α ^ 2 / (2 * (paPsi f i * paPsi f j)) * paMeasure.real (T tj)) :=
              mul_le_mul_of_nonneg_right hsub_le (by positivity)
          _ ≤ (s : ℝ) * (α ^ 2 / (paPsi f i * paPsi f j) * paMeasure.real (T tj)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by positivity) (mul_pos hψi hψj)
                  (by linarith [mul_pos hψi hψj])) measureReal_nonneg) (Nat.cast_nonneg s)
          _ = α ^ 2 * (s : ℝ) / (paPsi f i * paPsi f j) * paMeasure.real (T tj) := by ring
      rw [mul_add]; exact add_le_add h1 h2
    calc ∫ ω, (pairEdgeCount f s i j ω : ℝ) ∂paMeasure
        = ∑ tj ∈ Finset.Icc 2 s, ∫ ω in T tj, (pairEdgeCount f s i j ω : ℝ) ∂paMeasure := hint_part
      _ ≤ ∑ tj ∈ Finset.Icc 2 s,
            (6 * C_f⁻¹ * (s : ℝ) * Real.exp (-C₂ * α) +
              (α / (2 * paPsi f i) + α ^ 2 * (s : ℝ) / (paPsi f i * paPsi f j)) *
                paMeasure.real (T tj)) := Finset.sum_le_sum fun tj htj ↦ by
            have h1 := htele_sum tj htj
            have h2 := hstep_sum tj htj
            linarith
      _ = ((Finset.Icc 2 s).card : ℝ) * (6 * C_f⁻¹ * (s : ℝ) * Real.exp (-C₂ * α)) +
            (α / (2 * paPsi f i) + α ^ 2 * (s : ℝ) / (paPsi f i * paPsi f j)) *
              ∑ tj ∈ Finset.Icc 2 s, paMeasure.real (T tj) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (s : ℝ) * (6 * C_f⁻¹ * (s : ℝ) * Real.exp (-C₂ * α)) +
            (α / (2 * paPsi f i) + α ^ 2 * (s : ℝ) / (paPsi f i * paPsi f j)) * 1 := by
            gcongr
      _ ≤ C₁ * (s : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2) +
            (Real.log (t : ℝ)) ^ 2 / (2 * paPsi f i) +
            (Real.log (t : ℝ)) ^ 4 * (s : ℝ) / (paPsi f i * paPsi f j) := by
            have hC₁_ge : 6 * C_f⁻¹ ≤ C₁ := le_max_right _ _
            have hexp_nn : 0 ≤ (s : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2) := by
              positivity
            have hlead : (s : ℝ) * (6 * C_f⁻¹ * (s : ℝ) * Real.exp (-C₂ * α)) ≤
                C₁ * (s : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2) := by
              rw [show (s : ℝ) * (6 * C_f⁻¹ * (s : ℝ) * Real.exp (-C₂ * α)) =
                  (6 * C_f⁻¹) * ((s : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2)) by
                  dsimp only [α]; ring,
                show C₁ * (s : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2) =
                  C₁ * ((s : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2)) by ring]
              exact mul_le_mul_of_nonneg_right hC₁_ge hexp_nn
            dsimp only [α] at *
            have hpow : (Real.log (t : ℝ) ^ 2) ^ 2 = Real.log (t : ℝ) ^ 4 := by ring
            rw [hpow, mul_one]; linarith

/-! ### 3. Expected Simple-Edge Count Bound (Theorem 8 Sharp Repair) -/

private lemma simpleEdgeCount_paGraph_le (f : ℝ → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PASample) :
    simpleEdgeCount (paGraph f t ω) ≤ t := by
  classical
  set G := paGraph f t ω
  have hE := finite_edgeSet_paGraph f t ω
  have hadj : ∀ p : G.toSimpleGraph.edgeSet, G.toSimpleGraph.Adj p.1.out.1 p.1.out.2 :=
    fun p ↦ G.toSimpleGraph.mem_edgeSet.mp (by rw [Sym2.mk_fst_out_snd_out]; exact p.2)
  let edgeLift : G.toSimpleGraph.edgeSet → ℕ := fun p ↦ Classical.choose (hadj p).2
  have hspec : ∀ p : G.toSimpleGraph.edgeSet,
      G.IsLink (edgeLift p) (p.1.out.1 : ℕ) (p.1.out.2 : ℕ) :=
    fun p ↦ Classical.choose_spec (hadj p).2
  have hmem : ∀ p ∈ (Set.univ : Set G.toSimpleGraph.edgeSet), edgeLift p ∈ E(G) :=
    fun p _ ↦ (hspec p).edge_mem
  have hinj : Set.InjOn edgeLift Set.univ := fun p₁ _ p₂ _ heq ↦ Subtype.ext <| by
    rw [← Sym2.mk_fst_out_snd_out p₁.1, ← Sym2.mk_fst_out_snd_out p₂.1, Sym2.eq_iff]
    rcases (hspec p₁).eq_and_eq_or_eq_and_eq (heq ▸ hspec p₂) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    exacts [Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩, Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩]
  rw [simpleEdgeCount_def, ← Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact (Set.ncard_le_ncard_of_injOn edgeLift hmem hinj hE).trans_eq <| by
    rw [edgeSet_paGraph, max_eq_right ht, ncard_coe_finset, Nat.card_Icc]; omega

private lemma measurable_vertexCount (f : ℝ → ℝ) (t : ℕ) : Measurable (vertexCount f t) :=
  (measurable_vertexCount_paFiltration f t).mono (paFiltration.le t) le_rfl

private lemma integrable_simpleEdgeCount_paGraph (f : ℝ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ (simpleEdgeCount (paGraph f t ω) : ℝ)) paMeasure :=
  Integrable.of_bound
    ((measurable_from_top.comp ((measurable_paFiltration_comp_paGraph f t simpleEdgeCount).mono
      (paFiltration.le t) le_rfl)).aestronglyMeasurable)
    (t : ℝ) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast simpleEdgeCount_paGraph_le f ht ω)

private lemma sum_Icc_inv_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hk1_pos.ne']; ring
      linarith
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk)]
    linarith

private lemma sum_Ioc_sub_eq (v : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, (v (k - 1) - v k) = v a - v b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    have hIoc : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring

private lemma rpow_neg_le_sub_rpow {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ (-(p + 1)) ≤
      (min 1 p)⁻¹ * (((k - 1 : ℕ) : ℝ) ^ (-p) - (k : ℝ) ^ (-p)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hstep : min 1 p / (k : ℝ) ≤ (k : ℝ) ^ p / ((k - 1 : ℕ) : ℝ) ^ p - 1 := by
    rcases le_or_gt p 1 with hp1 | hp1
    · rw [min_eq_right hp1]
      have hgm := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hp1) hp.le
        zero_le_one (div_nonneg hk1_pos.le hk_pos.le) (sub_add_cancel 1 p)
      rw [Real.one_rpow, one_mul, mul_one, Real.div_rpow hk1_pos.le hk_pos.le] at hgm
      have hnum : (1 - p) + p * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) = 1 - p / (k : ℝ) := by
        rw [hcast]; field_simp [hk_pos.ne']; ring
      rw [hnum] at hgm
      have hpk_lt : p / (k : ℝ) < 1 :=
        (div_lt_one hk_pos).mpr (hp1.trans_lt (by exact_mod_cast (by omega : 1 < k)))
      have hden_pos : 0 < 1 - p / (k : ℝ) := sub_pos.mpr hpk_lt
      have hinv := inv_anti₀ (div_pos (Real.rpow_pos_of_pos hk1_pos p)
        (Real.rpow_pos_of_pos hk_pos p)) hgm
      rw [inv_div] at hinv
      have h1pk : 1 + p / (k : ℝ) ≤ (1 - p / (k : ℝ))⁻¹ := by
        rw [← one_div, le_div_iff₀ hden_pos]
        nlinarith [sq_nonneg (p / (k : ℝ))]
      linarith
    · rw [min_eq_left hp1.le]
      have hratio_ge : 1 ≤ (k : ℝ) / ((k - 1 : ℕ) : ℝ) :=
        (one_le_div hk1_pos).mpr (by linarith)
      have hrpow := Real.rpow_le_rpow_of_exponent_le hratio_ge hp1.le
      rw [Real.rpow_one, Real.div_rpow hk_pos.le hk1_pos.le] at hrpow
      have h1k : 1 + 1 / (k : ℝ) ≤ (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by
        rw [hcast, le_div_iff₀ (by linarith)]
        field_simp [hk_pos.ne']; linarith
      linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hk_pos.le (-p))
  have hlhs : (k : ℝ) ^ (-p) * (min 1 p / (k : ℝ)) = min 1 p * (k : ℝ) ^ (-(p + 1)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (k : ℝ)]
    rw [show (k : ℝ) ^ (-p) * (min 1 p * (k : ℝ) ^ (-1 : ℝ)) =
        min 1 p * ((k : ℝ) ^ (-p) * (k : ℝ) ^ (-1 : ℝ)) by ring, ← Real.rpow_add hk_pos]
    congr 2; ring
  have hrhs : (k : ℝ) ^ (-p) * ((k : ℝ) ^ p / ((k - 1 : ℕ) : ℝ) ^ p - 1) =
      ((k - 1 : ℕ) : ℝ) ^ (-p) - (k : ℝ) ^ (-p) := by
    rw [mul_sub, mul_one, div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hk_pos,
      neg_add_cancel, Real.rpow_zero, one_mul, ← Real.rpow_neg hk1_pos.le]
  rw [hlhs, hrhs] at hmul
  exact (le_inv_mul_iff₀ (lt_min zero_lt_one hp)).mpr hmul

private lemma sum_Ioc_rpow_neg_le {β : ℝ} (hβ : 1 < β) {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Ioc a b, (k : ℝ) ^ (-β) ≤ (min 1 (β - 1))⁻¹ * (a : ℝ) ^ (1 - β) := by
  have hp : 0 < β - 1 := sub_pos.mpr hβ
  have hmin : 0 < min 1 (β - 1) := lt_min zero_lt_one hp
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ioc_eq_empty_of_le hba, Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.mpr hmin.le) (Real.rpow_nonneg (Nat.cast_nonneg a) _)
  · calc ∑ k ∈ Finset.Ioc a b, (k : ℝ) ^ (-β)
        ≤ ∑ k ∈ Finset.Ioc a b, (min 1 (β - 1))⁻¹ *
            (((k - 1 : ℕ) : ℝ) ^ (-(β - 1)) - (k : ℝ) ^ (-(β - 1))) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
            simpa [show -((β - 1) + 1) = -β by ring] using rpow_neg_le_sub_rpow hp hk2
      _ = (min 1 (β - 1))⁻¹ * ∑ k ∈ Finset.Ioc a b,
            (((k - 1 : ℕ) : ℝ) ^ (-(β - 1)) - (k : ℝ) ^ (-(β - 1))) := by
          rw [← Finset.mul_sum]
      _ = (min 1 (β - 1))⁻¹ * ((a : ℝ) ^ (-(β - 1)) - (b : ℝ) ^ (-(β - 1))) := by
          rw [sum_Ioc_sub_eq (fun k ↦ (k : ℝ) ^ (-(β - 1))) hab.le]
      _ ≤ (min 1 (β - 1))⁻¹ * (a : ℝ) ^ (1 - β) := by
          rw [show -(β - 1) = 1 - β by ring]
          exact mul_le_mul_of_nonneg_left
            (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg b) _)) (inv_nonneg.mpr hmin.le)

private lemma sum_Icc_one_rpow_neg_le {β : ℝ} (hβ : 1 < β) (b : ℕ) :
    ∑ k ∈ Finset.Icc 1 b, (k : ℝ) ^ (-β) ≤ 1 + (min 1 (β - 1))⁻¹ := by
  rcases b.eq_zero_or_pos with rfl | hb
  · rw [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]
    positivity
  · rw [show Finset.Icc 1 b = insert 1 (Finset.Ioc 1 b) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega,
      Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    simpa using add_le_add_left (sum_Ioc_rpow_neg_le hβ le_rfl (b := b)) 1

private lemma sum_Ioc_rpow_inv_bound {β : ℝ} (hβ : 1 < β) {i N₀ : ℕ} (hi : 1 ≤ i)
    {x : ℝ} (hx : 0 < x) :
    ∑ j ∈ Finset.Ioc (max i ⌊x / (i : ℝ)⌋₊) N₀, (j : ℝ) ^ (-β) ≤
      (min 1 (β - 1))⁻¹ * (2 : ℝ) ^ (β - 1) * x ^ (1 - β) * (i : ℝ) ^ (β - 1) := by
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  let M : ℕ := ⌊x / (i : ℝ)⌋₊
  have h1 : ∑ j ∈ Finset.Ioc (max i M) N₀, (j : ℝ) ^ (-β) ≤
      (min 1 (β - 1))⁻¹ * ((max i M : ℕ) : ℝ) ^ (1 - β) :=
    sum_Ioc_rpow_neg_le hβ (hi.trans (le_max_left i M))
  have hmax_ge : x / (2 * (i : ℝ)) ≤ ((max i M : ℕ) : ℝ) := by
    have hlt : x / (i : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : M + 1 ≤ 2 * max i M := by omega
    have hleR : (M : ℝ) + 1 ≤ 2 * ((max i M : ℕ) : ℝ) := by exact_mod_cast hle
    have h2 : x / (i : ℝ) ≤ 2 * ((max i M : ℕ) : ℝ) := hlt.le.trans hleR
    rw [div_le_iff₀ (by positivity)] at h2 ⊢
    linarith
  have hrpow : ((max i M : ℕ) : ℝ) ^ (1 - β) ≤ (x / (2 * (i : ℝ))) ^ (1 - β) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hmax_ge (by linarith)
  have hrew : (x / (2 * (i : ℝ))) ^ (1 - β) =
      (2 : ℝ) ^ (β - 1) * x ^ (1 - β) * (i : ℝ) ^ (β - 1) := by
    rw [Real.div_rpow hx.le (by positivity), Real.mul_rpow (by norm_num) hi_pos.le,
      div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hi_pos.le]
    have h2e : -(1 - β) = β - 1 := by ring
    rw [h2e]; ring
  have hmin_nn : 0 ≤ (min 1 (β - 1))⁻¹ := by
    have : 0 < β - 1 := sub_pos.mpr hβ
    positivity
  calc ∑ j ∈ Finset.Ioc (max i M) N₀, (j : ℝ) ^ (-β)
      ≤ (min 1 (β - 1))⁻¹ * ((max i M : ℕ) : ℝ) ^ (1 - β) := h1
    _ ≤ (min 1 (β - 1))⁻¹ * ((2 : ℝ) ^ (β - 1) * x ^ (1 - β) * (i : ℝ) ^ (β - 1)) :=
        mul_le_mul_of_nonneg_left (hrpow.trans_eq hrew) hmin_nn
    _ = (min 1 (β - 1))⁻¹ * (2 : ℝ) ^ (β - 1) * x ^ (1 - β) * (i : ℝ) ^ (β - 1) := by ring

private lemma t_mul_exp_neg_rpow_le {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t → (t : ℝ) * Real.exp (-c * (t : ℝ) ^ α) ≤ C := by
  let k : ℕ := ⌈1 / α⌉₊
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hαk : 1 ≤ α * (k : ℝ) := by
    have h := Nat.le_ceil (1 / α)
    rwa [div_le_iff₀ hα, mul_comm] at h
  refine ⟨(k.factorial : ℝ) / c ^ k, by positivity, fun t ht ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := by positivity
  let x : ℝ := c * (t : ℝ) ^ α
  have hx_pos : 0 < x := by positivity
  have hexp := Real.pow_div_factorial_le_exp x hx_pos.le k
  have hexp_inv : Real.exp (-x) ≤ (k.factorial : ℝ) / x ^ k := by
    rw [Real.exp_neg]
    have hxpow_pos : 0 < x ^ k := pow_pos hx_pos k
    have h1 := inv_anti₀ (div_pos hxpow_pos (by positivity)) hexp
    rwa [inv_div] at h1
  have hxpow_eq : x ^ k = c ^ k * (t : ℝ) ^ (α * (k : ℝ)) := by
    dsimp only [x]
    rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ α) k, ← Real.rpow_mul ht_pos.le]
  have ht_le : (t : ℝ) ≤ (t : ℝ) ^ (α * (k : ℝ)) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 hαk
  calc (t : ℝ) * Real.exp (-c * (t : ℝ) ^ α)
      ≤ (t : ℝ) * ((k.factorial : ℝ) / (c ^ k * (t : ℝ) ^ (α * (k : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
        simpa [x, hxpow_eq] using hexp_inv
    _ = ((k.factorial : ℝ) / c ^ k) * ((t : ℝ) / (t : ℝ) ^ (α * (k : ℝ))) := by ring
    _ ≤ ((k.factorial : ℝ) / c ^ k) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr ht_le) (by positivity)
    _ = (k.factorial : ℝ) / c ^ k := mul_one _

private lemma rpow_mul_exp_neg_sq_log_le {a b : ℝ} (hb : 0 < b) {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) ^ a * Real.exp (-b * (Real.log (t : ℝ)) ^ 2) ≤ Real.exp (a ^ 2 / (4 * b)) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  let u : ℝ := Real.log (t : ℝ)
  rw [Real.rpow_def_of_pos ht_pos a, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (2 * b * u - a) ^ 2 / (4 * b) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : u * a + -b * u ^ 2 = a ^ 2 / (4 * b) - (2 * b * u - a) ^ 2 / (4 * b) := by
    field_simp [hb.ne']; ring
  linarith

private lemma log_pow_le_rpow_mul {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) {t : ℕ}
    (ht : 1 ≤ t) :
    (Real.log (t : ℝ)) ^ m ≤ ((m : ℝ) / η) ^ m * (t : ℝ) ^ η := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
  have h1 := Real.log_le_rpow_div ht_pos.le (div_pos hη hm_pos)
  have h2 : Real.log (t : ℝ) ≤ ((m : ℝ) / η) * (t : ℝ) ^ (η / (m : ℝ)) :=
    h1.trans_eq (by field_simp [hm_pos.ne', hη.ne'])
  calc (Real.log (t : ℝ)) ^ m
      ≤ (((m : ℝ) / η) * (t : ℝ) ^ (η / (m : ℝ))) ^ m := pow_le_pow_left₀ hlog_nn h2 m
    _ = ((m : ℝ) / η) ^ m * ((t : ℝ) ^ (η / (m : ℝ))) ^ m := mul_pow _ _ m
    _ = ((m : ℝ) / η) ^ m * (t : ℝ) ^ η := by
        rw [← Real.rpow_natCast ((t : ℝ) ^ (η / (m : ℝ))) m, ← Real.rpow_mul ht_pos.le,
          div_mul_cancel₀ η hm_pos.ne']

private lemma simpleEdgeCount_paGraph_det_le (f : ℝ → ℝ) {t L N₀ : ℕ} (ht : 1 ≤ t)
    (hL : 1 ≤ L) (M : ℕ → ℕ) {ω : PASample} (hVN₀ : vertexCount f t ω ≤ N₀) :
    (simpleEdgeCount (paGraph f t ω) : ℝ) ≤
      (L : ℝ) * (N₀ : ℝ) + ∑ i ∈ Finset.Ioc L N₀, (M i : ℝ) +
        ∑ i ∈ Finset.Ioc L N₀, ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
          (pairEdgeCount f t i j ω : ℝ) := by
  let V := vertexCount f t ω
  let g (i j : ℕ) : ℝ := if 1 ≤ pairEdgeCount f t i j ω then 1 else 0
  have hg_nn : ∀ i j : ℕ, 0 ≤ g i j := fun i j ↦ by dsimp only [g]; split_ifs <;> norm_num
  have hstep1 : (simpleEdgeCount (paGraph f t ω) : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 N₀, ∑ j ∈ Finset.Ioc i N₀, g i j := by
    rw [simpleEdgeCount_paGraph_eq_sum_pairEdgeCount f ht ω, Nat.cast_sum]
    have hcast : ∀ i : ℕ, ((∑ j ∈ Finset.Ioc i V,
        if 1 ≤ pairEdgeCount f t i j ω then 1 else 0 : ℕ) : ℝ) =
        ∑ j ∈ Finset.Ioc i V, g i j := fun i ↦ by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun i _ ↦ hcast i]
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ioc_subset_Ioc_right hVN₀) fun j _ _ ↦ hg_nn i j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hVN₀)
        fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ hg_nn i j)
  have hsplit_i : Finset.Icc 1 N₀ = Finset.Icc 1 (min L N₀) ∪ Finset.Ioc L N₀ := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj_i : Disjoint (Finset.Icc 1 (min L N₀)) (Finset.Ioc L N₀) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hhead : ∑ i ∈ Finset.Icc 1 (min L N₀), ∑ j ∈ Finset.Ioc i N₀, g i j ≤
      (L : ℝ) * (N₀ : ℝ) := by
    have hinner : ∀ i ∈ Finset.Icc 1 (min L N₀), ∑ j ∈ Finset.Ioc i N₀, g i j ≤ (N₀ : ℝ) :=
      fun i _ ↦ (Finset.sum_le_sum fun j _ ↦ (by
        dsimp only [g]; split_ifs <;> norm_num : g i j ≤ 1)).trans <| by
        simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.sub_le N₀ i
    refine (Finset.sum_le_sum hinner).trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((min L N₀ + 1 - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by omega : min L N₀ + 1 - 1 ≤ L)
    exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg N₀)
  have htail : ∑ i ∈ Finset.Ioc L N₀, ∑ j ∈ Finset.Ioc i N₀, g i j ≤
      ∑ i ∈ Finset.Ioc L N₀, (M i : ℝ) +
        ∑ i ∈ Finset.Ioc L N₀, ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
          (pairEdgeCount f t i j ω : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsplit_j : Finset.Ioc i N₀ =
        Finset.Ioc i (min (M i) N₀) ∪ Finset.Ioc (max i (M i)) N₀ := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj_j : Disjoint (Finset.Ioc i (min (M i) N₀)) (Finset.Ioc (max i (M i)) N₀) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit_j, Finset.sum_union hdisj_j]
    have hpart1 : ∑ j ∈ Finset.Ioc i (min (M i) N₀), g i j ≤ (M i : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ (by
        dsimp only [g]; split_ifs <;> norm_num : g i j ≤ 1)).trans <| by
        simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
        exact_mod_cast (Nat.sub_le _ i).trans (min_le_left _ _)
    have hpart2 : ∑ j ∈ Finset.Ioc (max i (M i)) N₀, g i j ≤
        ∑ j ∈ Finset.Ioc (max i (M i)) N₀, (pairEdgeCount f t i j ω : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ by
        dsimp only [g]; split_ifs with h
        · exact_mod_cast h
        · exact Nat.cast_nonneg _
    exact add_le_add hpart1 hpart2
  rw [hsplit_i, Finset.sum_union hdisj_i] at hstep1
  linarith

/-- **Theorem 8 (sharp $f, \delta$-dependent repair, `\label{thm:edgesghat}`)**: for
`IsRVEdgeStep f γ` (`γ < 1`) and `δ > 0`, there exists `C > 0` depending on `f` and `δ` such that
`𝔼[|E(widehat{G}_t(f))|] ≤ C * t^{1 - γ + δ}` for all `t ≥ 1`. -/
theorem exists_integral_simpleEdgeCount_le {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure ≤ C * (t : ℝ) ^ (1 - γ + δ) := by
  by_cases hγ0 : γ = 0
  · refine ⟨1, one_pos, fun t ht ↦ ?_⟩
    subst hγ0; rw [sub_zero, one_mul]
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have hint_le : ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure ≤ (t : ℝ) := by
      calc ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure
          ≤ ∫ _ : PASample, (t : ℝ) ∂paMeasure :=
            integral_mono (integrable_simpleEdgeCount_paGraph f ht) (integrable_const _)
              fun ω ↦ by exact_mod_cast simpleEdgeCount_paGraph_le f ht ω
        _ = (t : ℝ) := by rw [integral_const, probReal_univ, one_smul]
    have hrpow : (t : ℝ) ≤ (t : ℝ) ^ (1 + δ) := by
      rw [Real.rpow_add ht_pos, Real.rpow_one]
      exact le_mul_of_one_le_right ht_pos.le (Real.one_le_rpow (by exact_mod_cast ht) hδ.le)
    exact hint_le.trans hrpow
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hf.index_nonneg (Ne.symm hγ0)
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    have h1γ_le : 1 - γ ≤ 1 := by linarith
    let ε : ℝ := min (δ / 4) ((1 - γ) / 4)
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_δ : ε ≤ δ / 4 := min_le_left _ _
    have hε_γ : ε ≤ (1 - γ) / 4 := min_le_right _ _
    let εψ : ℝ := min (γ / (4 * (1 - γ))) (δ / 8)
    have hεψ : 0 < εψ := lt_min (by positivity) (by positivity)
    have hεψ_γ : εψ ≤ γ / (4 * (1 - γ)) := min_le_left _ _
    have hεψ_δ : εψ ≤ δ / 8 := min_le_right _ _
    let β : ℝ := 1 / (1 - γ) - εψ
    have hβ : 1 < β := by
      have h1 : 1 / (1 - γ) - 1 = γ / (1 - γ) := by field_simp [h1γ.ne']; ring
      have h2 : γ / (4 * (1 - γ)) < γ / (1 - γ) := by
        rw [div_lt_div_iff₀ (by positivity) h1γ]; nlinarith
      linarith
    obtain ⟨C_v, hCv, c_v, hcv, hvc_tail⟩ := exists_paMeasure_real_vertexCount_gt_rpow_le hf hγ1 hε
    obtain ⟨C_bad, hC_bad, hbad_exp⟩ := t_mul_exp_neg_rpow_le hcv (half_pos h1γ)
    obtain ⟨C₁, hC₁, C₂, hC₂, hpair⟩ := exists_integral_pairEdgeCount_le hf hγ1
    obtain ⟨c_ψ, hc_ψ, hpsi⟩ := hf.exists_rpow_le_paPsi hγ1 hεψ
    let K_β : ℝ := (min 1 (β - 1))⁻¹
    have hKβ : 0 < K_β := by have : 0 < β - 1 := sub_pos.mpr hβ; positivity
    let K_log1 : ℝ := (1 : ℝ) / δ
    let K_log2 : ℝ := ((2 : ℝ) / (δ / 4)) ^ 2
    let K_log5 : ℝ := ((5 : ℝ) / (δ / 8)) ^ 5
    let M_N0 : ℝ := 1 + Real.log (max 1 C_v) + 2
    have hM_N0_pos : 0 < M_N0 := by
      have : 0 ≤ Real.log (max 1 C_v) := Real.log_nonneg (le_max_left 1 C_v)
      linarith
    let C : ℝ := 2 + C_bad + C_v * K_log2 + M_N0 * K_log1 +
      C₁ * C_v ^ 2 * Real.exp (25 / (4 * C₂)) +
      (C_v * K_log2 / 2) * c_ψ⁻¹ * (1 + K_β) +
      c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) * M_N0 * K_log5
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
    have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht_pos : (0 : ℝ) < t := by positivity
    have htrpow_ge1 : 1 ≤ (t : ℝ) ^ (1 - γ + δ) := Real.one_le_rpow ht1R (by linarith)
    by_cases ht2 : t ≤ 2
    · have hint_le : ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure ≤ 2 := by
        calc ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure
            ≤ ∫ _ : PASample, (t : ℝ) ∂paMeasure :=
              integral_mono (integrable_simpleEdgeCount_paGraph f ht) (integrable_const _)
                fun ω ↦ by exact_mod_cast simpleEdgeCount_paGraph_le f ht ω
          _ = (t : ℝ) := by rw [integral_const, probReal_univ, one_smul]
          _ ≤ 2 := by exact_mod_cast ht2
      have h2le : 2 ≤ C := by
        dsimp only [C]
        have : 0 ≤ C_bad + C_v * K_log2 + M_N0 * K_log1 +
            C₁ * C_v ^ 2 * Real.exp (25 / (4 * C₂)) +
            (C_v * K_log2 / 2) * c_ψ⁻¹ * (1 + K_β) +
            c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) * M_N0 * K_log5 := by positivity
        linarith
      exact hint_le.trans (by nlinarith)
    · have ht3 : 3 ≤ t := by omega
      have hlog3 : (1.0986 : ℝ) < Real.log (t : ℝ) :=
        (by norm_num : (1.0986 : ℝ) < 1.0986122885).trans <| Real.log_three_gt_d9.trans_le
          (Real.log_le_log (by norm_num) (by exact_mod_cast ht3))
      have hlog_ge1 : 1 ≤ Real.log (t : ℝ) := by linarith
      let L : ℕ := ⌊(Real.log (t : ℝ)) ^ 2⌋₊
      have hL1 : 1 ≤ L :=
        Nat.le_floor (by exact_mod_cast (by nlinarith : (1 : ℝ) ≤ Real.log (t : ℝ) ^ 2))
      let N₀ : ℕ := ⌊C_v * (t : ℝ) ^ (1 - γ + ε)⌋₊
      let M : ℕ → ℕ := fun i ↦ ⌊(t : ℝ) ^ (1 - γ) / (i : ℝ)⌋₊
      let E_bad : Set PASample :=
        {ω : PASample | C_v * (t : ℝ) ^ (1 - γ + ε) < (vertexCount f t ω : ℝ)}
      have hm_Ebad : MeasurableSet E_bad :=
        measurableSet_lt measurable_const (measurable_from_top.comp (measurable_vertexCount f t))
      have hsplit_int : ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure =
          (∫ ω in E_bad, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure) +
            (∫ ω in E_badᶜ, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure) := by
        have hsp := setIntegral_split_mem (integrable_simpleEdgeCount_paGraph f ht)
          MeasurableSet.univ hm_Ebad
        rwa [setIntegral_univ, Set.univ_inter, ← Set.compl_eq_univ_sdiff] at hsp
      have hE_bad_int : ∫ ω in E_bad, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure ≤
          C_bad * (t : ℝ) ^ (1 - γ + δ) := by
        have hbd : ∀ ω ∈ E_bad, (simpleEdgeCount (paGraph f t ω) : ℝ) ≤ (t : ℝ) := fun ω _ ↦ by
          exact_mod_cast simpleEdgeCount_paGraph_le f ht ω
        calc ∫ ω in E_bad, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure
            ≤ (t : ℝ) * paMeasure.real E_bad :=
              setIntegral_le_mul_measureReal (integrable_simpleEdgeCount_paGraph f ht) hm_Ebad hbd
          _ ≤ (t : ℝ) * Real.exp (-c_v * (t : ℝ) ^ ((1 - γ) / 2)) :=
              mul_le_mul_of_nonneg_left (hvc_tail t ht) ht_pos.le
          _ ≤ C_bad := hbad_exp t ht
          _ ≤ C_bad * (t : ℝ) ^ (1 - γ + δ) := le_mul_of_one_le_right hC_bad.le htrpow_ge1
      let C_det : ℝ := (L : ℝ) * (N₀ : ℝ) + ∑ i ∈ Finset.Ioc L N₀, (M i : ℝ)
      let G_sum (ω : PASample) : ℝ :=
        ∑ i ∈ Finset.Ioc L N₀, ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
          (pairEdgeCount f t i j ω : ℝ)
      have hint_Gsum : Integrable G_sum paMeasure :=
        integrable_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ integrable_pairEdgeCount f t i j
      have hGsum_nn : ∀ ω, 0 ≤ G_sum ω := fun ω ↦
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _
      have hdet_on : ∀ ω ∈ E_badᶜ, (simpleEdgeCount (paGraph f t ω) : ℝ) ≤ C_det + G_sum ω :=
        fun ω hω ↦ by
          simp only [E_bad, mem_compl_iff, mem_ofPred_eq, not_lt] at hω
          exact simpleEdgeCount_paGraph_det_le f ht hL1 M (Nat.le_floor hω)
      have hE_good_int : ∫ ω in E_badᶜ, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure ≤
          C_det + ∑ i ∈ Finset.Ioc L N₀, ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
            ∫ ω, (pairEdgeCount f t i j ω : ℝ) ∂paMeasure := by
        have hmono := setIntegral_mono_on (integrable_simpleEdgeCount_paGraph f ht).integrableOn
          ((integrable_const C_det).add hint_Gsum).integrableOn hm_Ebad.compl hdet_on
        dsimp only [Pi.add_apply] at hmono
        rw [integral_add (integrable_const C_det).integrableOn hint_Gsum.integrableOn,
          setIntegral_const, smul_eq_mul, mul_comm] at hmono
        have hCdet_nn : 0 ≤ C_det := by
          dsimp only [C_det]
          exact add_nonneg (mul_nonneg (Nat.cast_nonneg L) (Nat.cast_nonneg N₀))
            (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _)
        have hCdet_le : paMeasure.real E_badᶜ * C_det ≤ C_det := by
          simpa using mul_le_of_le_one_left hCdet_nn measureReal_le_one
        have hG_le : ∫ ω in E_badᶜ, G_sum ω ∂paMeasure ≤ ∫ ω, G_sum ω ∂paMeasure :=
          setIntegral_le_integral hint_Gsum (.of_forall hGsum_nn)
        have hG_eq : ∫ ω, G_sum ω ∂paMeasure =
            ∑ i ∈ Finset.Ioc L N₀, ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
              ∫ ω, (pairEdgeCount f t i j ω : ℝ) ∂paMeasure := by
          dsimp only [G_sum]
          rw [integral_finsetSum _ fun i _ ↦
            integrable_finsetSum _ fun j _ ↦ integrable_pairEdgeCount f t i j]
          exact Finset.sum_congr rfl fun i _ ↦
            integral_finsetSum _ fun j _ ↦ integrable_pairEdgeCount f t i j
        linarith
      have hN₀_le : (N₀ : ℝ) ≤ C_v * (t : ℝ) ^ (1 - γ + ε) := Nat.floor_le (by positivity)
      have hL_le : (L : ℝ) ≤ (Real.log (t : ℝ)) ^ 2 := Nat.floor_le (sq_nonneg _)
      have hlog2_le : (Real.log (t : ℝ)) ^ 2 ≤ K_log2 * (t : ℝ) ^ (δ / 4) := by
        simpa [K_log2] using log_pow_le_rpow_mul (m := 2) (by decide) (by positivity) ht
      have hterm1 : (L : ℝ) * (N₀ : ℝ) ≤ C_v * K_log2 * (t : ℝ) ^ (1 - γ + δ) := by
        calc (L : ℝ) * (N₀ : ℝ)
            ≤ (Real.log (t : ℝ)) ^ 2 * (C_v * (t : ℝ) ^ (1 - γ + ε)) :=
              mul_le_mul hL_le hN₀_le (Nat.cast_nonneg N₀) (sq_nonneg _)
          _ ≤ (K_log2 * (t : ℝ) ^ (δ / 4)) * (C_v * (t : ℝ) ^ (1 - γ + ε)) :=
              mul_le_mul_of_nonneg_right hlog2_le (by positivity)
          _ = C_v * K_log2 * ((t : ℝ) ^ (1 - γ + ε) * (t : ℝ) ^ (δ / 4)) := by ring
          _ = C_v * K_log2 * (t : ℝ) ^ (1 - γ + ε + δ / 4) := by
              rw [← Real.rpow_add ht_pos, add_assoc]
          _ ≤ C_v * K_log2 * (t : ℝ) ^ (1 - γ + δ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le ht1R (by linarith)) (by positivity)
      have hsum_inv_N₀ : ∑ i ∈ Finset.Icc 1 N₀, (i : ℝ)⁻¹ ≤ M_N0 * Real.log (t : ℝ) := by
        rcases N₀.eq_zero_or_pos with hN0 | hN1
        · rw [hN0, Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty]
          exact mul_nonneg hM_N0_pos.le (by positivity)
        · have hN₀_le2 : (N₀ : ℝ) ≤ max 1 C_v * (t : ℝ) ^ 2 := by
            have hpow2 : (t : ℝ) ^ (1 - γ + ε) ≤ (t : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le ht1R (by linarith)
            calc (N₀ : ℝ) ≤ C_v * (t : ℝ) ^ (1 - γ + ε) := hN₀_le
              _ ≤ max 1 C_v * (t : ℝ) ^ (2 : ℝ) :=
                  mul_le_mul (le_max_right 1 C_v) hpow2 (by positivity) (by positivity)
              _ = max 1 C_v * (t : ℝ) ^ 2 := by rw [Real.rpow_two]
          have hlog_N₀ : Real.log (N₀ : ℝ) ≤ Real.log (max 1 C_v) + 2 * Real.log (t : ℝ) := by
            have h1 := Real.log_le_log (by exact_mod_cast hN1) hN₀_le2
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
            simpa using h1
          have hhar := sum_Icc_inv_le_one_add_log hN1
          dsimp only [M_N0]
          nlinarith [show 0 ≤ Real.log (max 1 C_v) from Real.log_nonneg (le_max_left 1 C_v)]
      have hIoc_sub : Finset.Ioc L N₀ ⊆ Finset.Icc 1 N₀ := fun i hi ↦ by
        rw [Finset.mem_Ioc] at hi; rw [Finset.mem_Icc]; omega
      have hterm2 : ∑ i ∈ Finset.Ioc L N₀, (M i : ℝ) ≤ M_N0 * K_log1 * (t : ℝ) ^ (1 - γ + δ) := by
        have hM_le : ∀ i ∈ Finset.Ioc L N₀, (M i : ℝ) ≤ (t : ℝ) ^ (1 - γ) * (i : ℝ)⁻¹ :=
          fun i _ ↦ (Nat.floor_le (by positivity)).trans_eq (div_eq_mul_inv _ _)
        have hlog1_le : Real.log (t : ℝ) ≤ K_log1 * (t : ℝ) ^ δ := by
          simpa [K_log1] using log_pow_le_rpow_mul (m := 1) le_rfl hδ ht
        calc ∑ i ∈ Finset.Ioc L N₀, (M i : ℝ)
            ≤ ∑ i ∈ Finset.Ioc L N₀, (t : ℝ) ^ (1 - γ) * (i : ℝ)⁻¹ := Finset.sum_le_sum hM_le
          _ = (t : ℝ) ^ (1 - γ) * ∑ i ∈ Finset.Ioc L N₀, (i : ℝ)⁻¹ := by rw [← Finset.mul_sum]
          _ ≤ (t : ℝ) ^ (1 - γ) * ∑ i ∈ Finset.Icc 1 N₀, (i : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hIoc_sub fun _ _ _ ↦ by positivity)
                (by positivity)
          _ ≤ (t : ℝ) ^ (1 - γ) * (M_N0 * Real.log (t : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_inv_N₀ (by positivity)
          _ ≤ (t : ℝ) ^ (1 - γ) * (M_N0 * (K_log1 * (t : ℝ) ^ δ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog1_le hM_N0_pos.le)
                (by positivity)
          _ = M_N0 * K_log1 * ((t : ℝ) ^ (1 - γ) * (t : ℝ) ^ δ) := by ring
          _ = M_N0 * K_log1 * (t : ℝ) ^ (1 - γ + δ) := by rw [← Real.rpow_add ht_pos]
      have hpair_apply : ∀ i ∈ Finset.Ioc L N₀, ∀ j ∈ Finset.Ioc (max i (M i)) N₀,
          ∫ ω, (pairEdgeCount f t i j ω : ℝ) ∂paMeasure ≤
            C₁ * (t : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2) +
              (Real.log (t : ℝ)) ^ 2 / (2 * paPsi f i) +
              (Real.log (t : ℝ)) ^ 4 * (t : ℝ) / (paPsi f i * paPsi f j) := by
        intro i hi j hj
        have hLi : L < i := (Finset.mem_Ioc.mp hi).1
        have hlogi : (Real.log (t : ℝ)) ^ 2 < (i : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hLi)
        have hij : i < j := (le_max_left i (M i)).trans_lt (Finset.mem_Ioc.mp hj).1
        exact hpair ht le_rfl hlogi hij
      have hdbl_le : ∑ i ∈ Finset.Ioc L N₀, ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
            ∫ ω, (pairEdgeCount f t i j ω : ℝ) ∂paMeasure ≤
          (∑ i ∈ Finset.Ioc L N₀, ∑ _j ∈ Finset.Ioc (max i (M i)) N₀,
            C₁ * (t : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2)) +
          (∑ i ∈ Finset.Ioc L N₀, ∑ _j ∈ Finset.Ioc (max i (M i)) N₀,
            (Real.log (t : ℝ)) ^ 2 / (2 * paPsi f i)) +
          (∑ i ∈ Finset.Ioc L N₀, ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
            (Real.log (t : ℝ)) ^ 4 * (t : ℝ) / (paPsi f i * paPsi f j)) := by
        have h1 := Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpair_apply i hi j hj
        simp only [Finset.sum_add_distrib] at h1
        linarith
      have hcard_j : ∀ i : ℕ, ((Finset.Ioc (max i (M i)) N₀).card : ℝ) ≤ (N₀ : ℝ) := fun i ↦ by
        rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le N₀ (max i (M i))
      have hcard_i : ((Finset.Ioc L N₀).card : ℝ) ≤ (N₀ : ℝ) := by
        rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le N₀ L
      have hterm3A : (∑ i ∈ Finset.Ioc L N₀, ∑ _j ∈ Finset.Ioc (max i (M i)) N₀,
            C₁ * (t : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2)) ≤
          C₁ * C_v ^ 2 * Real.exp (25 / (4 * C₂)) * (t : ℝ) ^ (1 - γ + δ) := by
        let A : ℝ := C₁ * (t : ℝ) ^ 2 * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2)
        have hA_nn : 0 ≤ A := by positivity
        have hsumA : (∑ i ∈ Finset.Ioc L N₀, ∑ _j ∈ Finset.Ioc (max i (M i)) N₀, A) ≤
            (N₀ : ℝ) ^ 2 * A := by
          calc ∑ i ∈ Finset.Ioc L N₀, ∑ _j ∈ Finset.Ioc (max i (M i)) N₀, A
              ≤ ∑ _i ∈ Finset.Ioc L N₀, (N₀ : ℝ) * A := Finset.sum_le_sum fun i _ ↦ by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (hcard_j i) hA_nn
            _ = ((Finset.Ioc L N₀).card : ℝ) * ((N₀ : ℝ) * A) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N₀ : ℝ) * ((N₀ : ℝ) * A) := mul_le_mul_of_nonneg_right hcard_i (by positivity)
            _ = (N₀ : ℝ) ^ 2 * A := by ring
        have hN₀_sq : (N₀ : ℝ) ^ 2 ≤ C_v ^ 2 * (t : ℝ) ^ (2 * (1 - γ + ε)) := by
          calc (N₀ : ℝ) ^ 2 ≤ (C_v * (t : ℝ) ^ (1 - γ + ε)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg N₀) hN₀_le 2
            _ = C_v ^ 2 * ((t : ℝ) ^ (1 - γ + ε)) ^ 2 := mul_pow _ _ 2
            _ = C_v ^ 2 * (t : ℝ) ^ (2 * (1 - γ + ε)) := by
                rw [← Real.rpow_natCast ((t : ℝ) ^ (1 - γ + ε)) 2, ← Real.rpow_mul ht_pos.le,
                  Nat.cast_ofNat, mul_comm (1 - γ + ε) 2]
        have hpow5 : (t : ℝ) ^ (2 * (1 - γ + ε)) * (t : ℝ) ^ 2 ≤ (t : ℝ) ^ (5 : ℝ) := by
          rw [← Real.rpow_natCast (t : ℝ) 2, ← Real.rpow_add ht_pos]
          exact Real.rpow_le_rpow_of_exponent_le ht1R (by norm_num; linarith)
        have hbound5 : (t : ℝ) ^ (5 : ℝ) * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2) ≤
            Real.exp (25 / (4 * C₂)) := by
          simpa [show (5 : ℝ) ^ 2 = 25 by norm_num] using
            rpow_mul_exp_neg_sq_log_le (a := 5) hC₂ ht
        calc ∑ i ∈ Finset.Ioc L N₀, ∑ _j ∈ Finset.Ioc (max i (M i)) N₀, A
            ≤ (N₀ : ℝ) ^ 2 * A := hsumA
          _ ≤ (C_v ^ 2 * (t : ℝ) ^ (2 * (1 - γ + ε))) * A :=
              mul_le_mul_of_nonneg_right hN₀_sq hA_nn
          _ = C₁ * C_v ^ 2 * (((t : ℝ) ^ (2 * (1 - γ + ε)) * (t : ℝ) ^ 2) *
                Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2)) := by dsimp only [A]; ring
          _ ≤ C₁ * C_v ^ 2 * ((t : ℝ) ^ (5 : ℝ) * Real.exp (-C₂ * (Real.log (t : ℝ)) ^ 2)) := by
              gcongr
          _ ≤ C₁ * C_v ^ 2 * Real.exp (25 / (4 * C₂)) :=
              mul_le_mul_of_nonneg_left hbound5 (by positivity)
          _ ≤ C₁ * C_v ^ 2 * Real.exp (25 / (4 * C₂)) * (t : ℝ) ^ (1 - γ + δ) :=
              le_mul_of_one_le_right (by positivity) htrpow_ge1
      have hpsi_inv : ∀ {k : ℕ}, 1 ≤ k → (paPsi f k)⁻¹ ≤ c_ψ⁻¹ * (k : ℝ) ^ (-β) :=
        fun {k} hk ↦ by
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
          have h1 := (inv_le_inv₀ (paPsi_pos hf.1.1 k)
            (mul_pos hc_ψ (Real.rpow_pos_of_pos hk_pos _))).mpr (hpsi k hk)
          rwa [mul_inv, ← Real.rpow_neg hk_pos.le] at h1
      have hterm3B : (∑ i ∈ Finset.Ioc L N₀, ∑ _j ∈ Finset.Ioc (max i (M i)) N₀,
            (Real.log (t : ℝ)) ^ 2 / (2 * paPsi f i)) ≤
          (C_v * K_log2 / 2) * c_ψ⁻¹ * (1 + K_β) * (t : ℝ) ^ (1 - γ + δ) := by
        have hsum_psi : ∑ i ∈ Finset.Ioc L N₀, (paPsi f i)⁻¹ ≤ c_ψ⁻¹ * (1 + K_β) := by
          calc ∑ i ∈ Finset.Ioc L N₀, (paPsi f i)⁻¹
              ≤ ∑ i ∈ Finset.Ioc L N₀, c_ψ⁻¹ * (i : ℝ) ^ (-β) :=
                Finset.sum_le_sum fun i hi ↦ hpsi_inv (Finset.mem_Icc.mp (hIoc_sub hi)).1
            _ = c_ψ⁻¹ * ∑ i ∈ Finset.Ioc L N₀, (i : ℝ) ^ (-β) := by rw [← Finset.mul_sum]
            _ ≤ c_ψ⁻¹ * ∑ i ∈ Finset.Icc 1 N₀, (i : ℝ) ^ (-β) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hIoc_sub fun _ _ _ ↦ by positivity)
                  (by positivity)
            _ ≤ c_ψ⁻¹ * (1 + K_β) :=
                mul_le_mul_of_nonneg_left (sum_Icc_one_rpow_neg_le hβ N₀) (by positivity)
        have hinnerB : ∀ i ∈ Finset.Ioc L N₀,
            ∑ _j ∈ Finset.Ioc (max i (M i)) N₀, (Real.log (t : ℝ)) ^ 2 / (2 * paPsi f i) ≤
              ((N₀ : ℝ) * (Real.log (t : ℝ)) ^ 2 / 2) * (paPsi f i)⁻¹ := fun i _ ↦ by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hrew : (Real.log (t : ℝ)) ^ 2 / (2 * paPsi f i) =
              ((Real.log (t : ℝ)) ^ 2 / 2) * (paPsi f i)⁻¹ := by ring
          rw [hrew, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (paPsi_pos hf.1.1 i).le)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hcard_j i) (sq_nonneg _)) (by norm_num)
        calc ∑ i ∈ Finset.Ioc L N₀, ∑ _j ∈ Finset.Ioc (max i (M i)) N₀,
              (Real.log (t : ℝ)) ^ 2 / (2 * paPsi f i)
            ≤ ∑ i ∈ Finset.Ioc L N₀, ((N₀ : ℝ) * (Real.log (t : ℝ)) ^ 2 / 2) * (paPsi f i)⁻¹ :=
              Finset.sum_le_sum hinnerB
          _ = ((N₀ : ℝ) * (Real.log (t : ℝ)) ^ 2 / 2) * ∑ i ∈ Finset.Ioc L N₀, (paPsi f i)⁻¹ := by
              rw [← Finset.mul_sum]
          _ ≤ ((C_v * (t : ℝ) ^ (1 - γ + ε)) * (K_log2 * (t : ℝ) ^ (δ / 4)) / 2) *
                (c_ψ⁻¹ * (1 + K_β)) :=
              mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hN₀_le hlog2_le (sq_nonneg _)
                (by positivity)) (by norm_num)) hsum_psi (Finset.sum_nonneg fun _ _ ↦ by
                exact inv_nonneg.mpr (paPsi_pos hf.1.1 _).le) (by positivity)
          _ = (C_v * K_log2 / 2) * c_ψ⁻¹ * (1 + K_β) * (t : ℝ) ^ (1 - γ + ε + δ / 4) := by
              rw [show (C_v * (t : ℝ) ^ (1 - γ + ε)) * (K_log2 * (t : ℝ) ^ (δ / 4)) / 2 *
                  (c_ψ⁻¹ * (1 + K_β)) = (C_v * K_log2 / 2) * c_ψ⁻¹ * (1 + K_β) *
                  ((t : ℝ) ^ (1 - γ + ε) * (t : ℝ) ^ (δ / 4)) by ring,
                ← Real.rpow_add ht_pos, add_assoc]
          _ ≤ (C_v * K_log2 / 2) * c_ψ⁻¹ * (1 + K_β) * (t : ℝ) ^ (1 - γ + δ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le ht1R (by linarith)) (by positivity)
      have hterm3C : (∑ i ∈ Finset.Ioc L N₀, ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
            (Real.log (t : ℝ)) ^ 4 * (t : ℝ) / (paPsi f i * paPsi f j)) ≤
          c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) * M_N0 * K_log5 * (t : ℝ) ^ (1 - γ + δ) := by
        have hpsi_pair : ∀ {i j : ℕ}, 1 ≤ i → 1 ≤ j →
            (paPsi f i * paPsi f j)⁻¹ ≤ c_ψ⁻¹ ^ 2 * (i : ℝ) ^ (-β) * (j : ℝ) ^ (-β) :=
          fun {i j} hi1 hj1 ↦ by
            rw [mul_inv]
            exact (mul_le_mul (hpsi_inv hi1) (hpsi_inv hj1)
              (inv_nonneg.mpr (paPsi_pos hf.1.1 j).le)
              (mul_nonneg (inv_nonneg.mpr hc_ψ.le)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans_eq (by ring)
        have hinnerC : ∀ i ∈ Finset.Ioc L N₀,
            ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
              (Real.log (t : ℝ)) ^ 4 * (t : ℝ) / (paPsi f i * paPsi f j) ≤
            (Real.log (t : ℝ)) ^ 4 * (t : ℝ) * c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) *
              (t : ℝ) ^ ((1 - γ) * (1 - β)) * (i : ℝ)⁻¹ := fun i hi ↦ by
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (hIoc_sub hi)).1
          have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi1
          have hterm_j : ∀ j ∈ Finset.Ioc (max i (M i)) N₀,
              (Real.log (t : ℝ)) ^ 4 * (t : ℝ) / (paPsi f i * paPsi f j) ≤
                ((Real.log (t : ℝ)) ^ 4 * (t : ℝ) * c_ψ⁻¹ ^ 2 * (i : ℝ) ^ (-β)) *
                  (j : ℝ) ^ (-β) := fun j hj ↦ by
            have hj1 : 1 ≤ j := hi1.trans ((le_max_left i (M i)).trans_lt
              (Finset.mem_Ioc.mp hj).1).le
            rw [div_eq_mul_inv]
            exact (mul_le_mul_of_nonneg_left (hpsi_pair hi1 hj1) (by positivity)).trans_eq
              (by ring)
          have hsum_j := sum_Ioc_rpow_inv_bound hβ hi1 (x := (t : ℝ) ^ (1 - γ)) (by positivity)
            (N₀ := N₀)
          have hfac : ((i : ℝ) ^ (-β)) * (i : ℝ) ^ (β - 1) = (i : ℝ)⁻¹ := by
            rw [← Real.rpow_add hi_pos, show -β + (β - 1) = -1 by ring, Real.rpow_neg_one]
          calc ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
                (Real.log (t : ℝ)) ^ 4 * (t : ℝ) / (paPsi f i * paPsi f j)
              ≤ ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
                  ((Real.log (t : ℝ)) ^ 4 * (t : ℝ) * c_ψ⁻¹ ^ 2 * (i : ℝ) ^ (-β)) *
                    (j : ℝ) ^ (-β) := Finset.sum_le_sum hterm_j
            _ = ((Real.log (t : ℝ)) ^ 4 * (t : ℝ) * c_ψ⁻¹ ^ 2 * (i : ℝ) ^ (-β)) *
                  ∑ j ∈ Finset.Ioc (max i (M i)) N₀, (j : ℝ) ^ (-β) := by
                rw [← Finset.mul_sum]
            _ ≤ ((Real.log (t : ℝ)) ^ 4 * (t : ℝ) * c_ψ⁻¹ ^ 2 * (i : ℝ) ^ (-β)) *
                  (K_β * (2 : ℝ) ^ (β - 1) * ((t : ℝ) ^ (1 - γ)) ^ (1 - β) *
                    (i : ℝ) ^ (β - 1)) :=
                mul_le_mul_of_nonneg_left hsum_j (by positivity)
            _ = (Real.log (t : ℝ)) ^ 4 * (t : ℝ) * c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) *
                  (t : ℝ) ^ ((1 - γ) * (1 - β)) * (((i : ℝ) ^ (-β)) * (i : ℝ) ^ (β - 1)) := by
                rw [← Real.rpow_mul ht_pos.le]; ring
            _ = (Real.log (t : ℝ)) ^ 4 * (t : ℝ) * c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) *
                  (t : ℝ) ^ ((1 - γ) * (1 - β)) * (i : ℝ)⁻¹ := by rw [hfac]
        have hlog5_le : (Real.log (t : ℝ)) ^ 5 ≤ K_log5 * (t : ℝ) ^ (δ / 8) := by
          simpa [K_log5] using log_pow_le_rpow_mul (m := 5) (by decide) (by positivity) ht
        have hexp_3C : 1 + (1 - γ) * (1 - β) + δ / 8 ≤ 1 - γ + δ := by
          have h1 : 1 + (1 - γ) * (1 - β) = 1 - γ + (1 - γ) * εψ := by
            dsimp only [β]; field_simp [h1γ.ne']; ring
          have h2 : (1 - γ) * εψ ≤ δ / 8 :=
            (mul_le_of_le_one_left hεψ.le h1γ_le).trans hεψ_δ
          linarith
        calc ∑ i ∈ Finset.Ioc L N₀, ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
              (Real.log (t : ℝ)) ^ 4 * (t : ℝ) / (paPsi f i * paPsi f j)
            ≤ ∑ i ∈ Finset.Ioc L N₀, ((Real.log (t : ℝ)) ^ 4 * (t : ℝ) * c_ψ⁻¹ ^ 2 * K_β *
                (2 : ℝ) ^ (β - 1) * (t : ℝ) ^ ((1 - γ) * (1 - β))) * (i : ℝ)⁻¹ :=
              Finset.sum_le_sum hinnerC
          _ = ((Real.log (t : ℝ)) ^ 4 * (t : ℝ) * c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) *
                (t : ℝ) ^ ((1 - γ) * (1 - β))) * ∑ i ∈ Finset.Ioc L N₀, (i : ℝ)⁻¹ := by
              rw [← Finset.mul_sum]
          _ ≤ ((Real.log (t : ℝ)) ^ 4 * (t : ℝ) * c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) *
                (t : ℝ) ^ ((1 - γ) * (1 - β))) * (M_N0 * Real.log (t : ℝ)) :=
              mul_le_mul_of_nonneg_left
                ((Finset.sum_le_sum_of_subset_of_nonneg hIoc_sub fun _ _ _ ↦ by
                  positivity).trans hsum_inv_N₀)
                (by positivity)
          _ = c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) * M_N0 *
                ((Real.log (t : ℝ)) ^ 5 * ((t : ℝ) * (t : ℝ) ^ ((1 - γ) * (1 - β)))) := by ring
          _ ≤ c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) * M_N0 *
                ((K_log5 * (t : ℝ) ^ (δ / 8)) *
                  ((t : ℝ) * (t : ℝ) ^ ((1 - γ) * (1 - β)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hlog5_le (by positivity)) (by positivity)
          _ = c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) * M_N0 * K_log5 *
                ((t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ ((1 - γ) * (1 - β)) * (t : ℝ) ^ (δ / 8)) := by
              rw [Real.rpow_one]; ring
          _ = c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) * M_N0 * K_log5 *
                (t : ℝ) ^ (1 + (1 - γ) * (1 - β) + δ / 8) := by
              rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
          _ ≤ c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) * M_N0 * K_log5 * (t : ℝ) ^ (1 - γ + δ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le ht1R hexp_3C) (by positivity)
      have hC_det_le : C_det ≤
          C_v * K_log2 * (t : ℝ) ^ (1 - γ + δ) + M_N0 * K_log1 * (t : ℝ) ^ (1 - γ + δ) :=
        add_le_add hterm1 hterm2
      have hdbl_sum : ∑ i ∈ Finset.Ioc L N₀, ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
            ∫ ω, (pairEdgeCount f t i j ω : ℝ) ∂paMeasure ≤
          C₁ * C_v ^ 2 * Real.exp (25 / (4 * C₂)) * (t : ℝ) ^ (1 - γ + δ) +
            (C_v * K_log2 / 2) * c_ψ⁻¹ * (1 + K_β) * (t : ℝ) ^ (1 - γ + δ) +
            c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) * M_N0 * K_log5 * (t : ℝ) ^ (1 - γ + δ) :=
        hdbl_le.trans (add_le_add (add_le_add hterm3A hterm3B) hterm3C)
      have hC_mul : C * (t : ℝ) ^ (1 - γ + δ) =
          2 * (t : ℝ) ^ (1 - γ + δ) + (C_bad * (t : ℝ) ^ (1 - γ + δ) +
            ((C_v * K_log2 * (t : ℝ) ^ (1 - γ + δ) + M_N0 * K_log1 * (t : ℝ) ^ (1 - γ + δ)) +
            (C₁ * C_v ^ 2 * Real.exp (25 / (4 * C₂)) * (t : ℝ) ^ (1 - γ + δ) +
              (C_v * K_log2 / 2) * c_ψ⁻¹ * (1 + K_β) * (t : ℝ) ^ (1 - γ + δ) +
              c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) * M_N0 * K_log5 * (t : ℝ) ^ (1 - γ + δ)))) := by
        dsimp only [C]; ring
      have h2_nn : 0 ≤ 2 * (t : ℝ) ^ (1 - γ + δ) := by positivity
      calc ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure
          = (∫ ω in E_bad, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure) +
              (∫ ω in E_badᶜ, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure) := hsplit_int
        _ ≤ C_bad * (t : ℝ) ^ (1 - γ + δ) + (C_det +
              ∑ i ∈ Finset.Ioc L N₀, ∑ j ∈ Finset.Ioc (max i (M i)) N₀,
                ∫ ω, (pairEdgeCount f t i j ω : ℝ) ∂paMeasure) :=
            add_le_add hE_bad_int hE_good_int
        _ ≤ C_bad * (t : ℝ) ^ (1 - γ + δ) +
              ((C_v * K_log2 * (t : ℝ) ^ (1 - γ + δ) + M_N0 * K_log1 * (t : ℝ) ^ (1 - γ + δ)) +
              (C₁ * C_v ^ 2 * Real.exp (25 / (4 * C₂)) * (t : ℝ) ^ (1 - γ + δ) +
                (C_v * K_log2 / 2) * c_ψ⁻¹ * (1 + K_β) * (t : ℝ) ^ (1 - γ + δ) +
                c_ψ⁻¹ ^ 2 * K_β * (2 : ℝ) ^ (β - 1) * M_N0 * K_log5 * (t : ℝ) ^ (1 - γ + δ))) :=
            add_le_add le_rfl (add_le_add hC_det_le hdbl_sum)
        _ ≤ C * (t : ℝ) ^ (1 - γ + δ) := by
            rw [hC_mul]; exact le_add_of_nonneg_left h2_nn

/-- **Theorem 8 (asymptotic unit-constant form, `\label{thm:edgesghat}`)**: for
`IsRVEdgeStep f γ` (`γ < 1`) and `δ > 0`, eventually as `t → ∞`,
`𝔼[|E(widehat{G}_t(f))|] ≤ t^{1 - γ + δ}`. -/
theorem eventually_integral_simpleEdgeCount_le {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in atTop,
      ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure ≤ (t : ℝ) ^ (1 - γ + δ) := by
  obtain ⟨C, _, hC⟩ := exists_integral_simpleEdgeCount_le hf hγ1 (half_pos hδ)
  have htend : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, htend.eventually_ge_atTop C] with t ht hCt
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  calc ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure
      ≤ C * (t : ℝ) ^ (1 - γ + δ / 2) := hC t ht
    _ ≤ (t : ℝ) ^ (δ / 2) * (t : ℝ) ^ (1 - γ + δ / 2) :=
        mul_le_mul_of_nonneg_right hCt (by positivity)
    _ = (t : ℝ) ^ (1 - γ + δ) := by
        rw [← Real.rpow_add ht_pos, show δ / 2 + (1 - γ + δ / 2) = 1 - γ + δ by ring]

end Papers.arxiv_2307_03732
