module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy and Antonio Carlos Fernandes,
   "A limit of nonplanar 5-body central configurations is nonplanar", arXiv:2308.12901 (v2),
   https://arxiv.org/abs/2308.12901 (DOI: https://doi.org/10.1007/s00205-023-01949-7). Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.PuiseuxWitness
public import PaperLib.Dynamics.NBody.WintnerConley

import Mathlib.Data.Nat.Nth
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Complex
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Normalization and Hampton–Moeckel Puiseux Curve Selection

Formalizes Section 3 steps (i)–(ii) and complex Puiseux curve selection over $(\mathbb{C} \setminus
\{0\})^r$ from Albouy–Fernandes (`arXiv:2308.12901`), together with semialgebraic real-to-complex
Puiseux tuple extraction used for central-configuration Taylor parametrizations.

## Main declarations

- `Dynamics.exists_step_one_normalization`: step (i) affine prefix normalization preserving
  `configDim` and `IsCentralConfig`.
- `Dynamics.isCentralConfigWith_of_tendsto`: limit stability of `IsCentralConfigWith` under
  collision-free convergence with nonzero total mass.
- `Dynamics.exists_normalized_centralConfig_seq`: combined steps (i)–(ii) normalization ($\lambda =
  M$), orthonormal coordinate alignment, and pigeonhole subsequence extraction.
- `exists_puiseux_pi_of_semialgebraic`: simultaneous Puiseux curve selection for finite
  products of semialgebraic functions on $(0, \delta)$.
- `exists_complexification_pi`: simultaneous complexification of finitely many real-analytic
  functions at $0$.
- `exists_puiseux_curve_of_dominant_coord`,
  `exists_puiseux_curve_of_infinite_torus`,
  `Dynamics.exists_puiseux_hyperbola_witness`: convergent complex Puiseux curve selection over
  algebraic torus varieties and hyperbola witness.

## Source correspondence

From `AlbouyFernandes_5bodies_v2.tex` (Section 3, lines 228–236):
- Normalization steps (i)–(ii) and pigeonhole extraction (lines 228–235):
  `Dynamics.exists_step_one_normalization`, `Dynamics.isCentralConfigWith_of_tendsto`,
  `Dynamics.exists_normalized_centralConfig_seq`.
- Proposition 3.1 (line 236): `exists_puiseux_curve_of_dominant_coord`,
  `exists_puiseux_curve_of_infinite_torus`,
  `Dynamics.exists_puiseux_hyperbola_witness`.
-/

public section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace Matrix

namespace Papers.«arxiv_2308_12901»

open _root_.Dynamics

/-! ### 1. Normalization Steps (i) & (ii) and Pigeonhole Extraction -/

namespace Dynamics

private lemma exists_perm_affineIndependent_prefix {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hN : 1 ≤ N) (q : Fin N → E) :
    ∃ (σ : Fin N ≃ Fin N) (hd : configDim q + 1 ≤ N),
      AffineIndependent ℝ (fun i : Fin (configDim q + 1) ↦ q (σ (Fin.castLE hd i))) ∧
      affineSpan ℝ (Set.range (fun i : Fin (configDim q + 1) ↦ q (σ (Fin.castLE hd i)))) =
        affineSpan ℝ (Set.range q) := by classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; set d := configDim q
  have hd : d + 1 ≤ N := by have := configDim_le_card_sub_one q; dsimp [d]; omega
  obtain ⟨s, hs_sub, hs_span, hs_indep, hs_card⟩ :=
    exists_affineIndependent_of_finiteDimensional ℝ E (Set.range q)
  have hfin : s.Finite := (Set.finite_range q).subset hs_sub
  let eFin : hfin.toFinset ≃ Fin (d + 1) := Fintype.equivFinOfCardEq <| by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card s hfin, hs_card,
      AffineSubspace.finDim_eq_finrank
        (mt (affineSpan_eq_bot ℝ).mp (Set.range_nonempty q).ne_empty),
      direction_affineSpan, ← configDim_def]; rfl
  choose f hf using fun i : Fin (d + 1) ↦ hs_sub (hfin.mem_toFinset.mp (eFin.symm i).2)
  let e₁ := Equiv.ofInjective f fun _ _ h ↦
    eFin.symm.injective (Subtype.ext (by rw [← hf, ← hf, h]))
  let e₂ := Equiv.ofInjective (Fin.castLE hd) (Fin.castLE_injective hd)
  let compl : ↥(Set.range (Fin.castLE hd : Fin (d + 1) → Fin N))ᶜ ≃ ↥(Set.range f)ᶜ :=
    Fintype.equivOfCardEq <| by
      rw [Fintype.card_compl_set, Fintype.card_compl_set]
      exact congrArg _ (Fintype.card_congr (e₂.symm.trans e₁))
  let σ : Fin N ≃ Fin N := ((Equiv.Set.sumCompl _).symm.trans
    ((e₂.symm.trans e₁).sumCongr compl)).trans (Equiv.Set.sumCompl (Set.range f))
  have hσ_pre : ∀ i : Fin (d + 1), σ (Fin.castLE hd i) = f i := fun i ↦ by
    have hm : Fin.castLE hd i ∈ Set.range (Fin.castLE hd : Fin (d + 1) → Fin N) := ⟨i, rfl⟩
    dsimp [σ]; rw [Equiv.Set.sumCompl_symm_apply_of_mem hm]; simp only [Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.trans_apply, show e₂.symm ⟨Fin.castLE hd i, hm⟩ = i from
        e₂.symm_apply_eq.mpr (Subtype.ext rfl)]; exact Equiv.Set.sumCompl_apply_inl _ (e₁ i)
  refine ⟨σ, hd, ?_, ?_⟩
  · rw [show (fun i : Fin (d + 1) ↦ q (σ (Fin.castLE hd i))) = fun i ↦ (eFin.symm i).1 from
      funext fun i ↦ by rw [hσ_pre i, hf i]]
    exact hs_indep.comp_embedding ⟨fun i ↦ ⟨(eFin.symm i).1, hfin.mem_toFinset.mp (eFin.symm i).2⟩,
      fun _ _ h ↦ eFin.symm.injective (Subtype.ext (Subtype.mk.inj h))⟩
  · rw [show Set.range (fun i : Fin (d + 1) ↦ q (σ (Fin.castLE hd i))) = s from by
      ext x; simp only [Set.mem_range, hσ_pre, hf]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hfin.mem_toFinset.mp (eFin.symm i).2, fun hx ↦
        ⟨eFin ⟨x, hfin.mem_toFinset.mpr hx⟩,
          congrArg Subtype.val (eFin.symm_apply_apply _)⟩⟩, hs_span]

private lemma tendsto_gramSchmidt_of_linearIndependent {p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {vLim : Fin p → E} (hvLim : LinearIndependent ℝ vLim)
    {w : ℕ → Fin p → E} (hw : ∀ j, Tendsto (fun κ ↦ w κ j) atTop (nhds (vLim j))) (j : Fin p) :
    Tendsto (fun κ ↦ gramSchmidtNormed ℝ (w κ) j) atTop (nhds (gramSchmidtNormed ℝ vLim j)) := by
  have hgs : ∀ n : ℕ, ∀ hn : n < p, Tendsto (fun κ ↦ gramSchmidt ℝ (w κ) ⟨n, hn⟩) atTop
      (nhds (gramSchmidt ℝ vLim ⟨n, hn⟩)) := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
    intro hn; have hgs_eq : ∀ f : Fin p → E, gramSchmidt ℝ f ⟨n, hn⟩ = f ⟨n, hn⟩ -
        ∑ i ∈ Finset.Iio (⟨n, hn⟩ : Fin p),
          (⟪gramSchmidt ℝ f i, f ⟨n, hn⟩⟫_ℝ / ‖gramSchmidt ℝ f i‖ ^ 2) • gramSchmidt ℝ f i :=
      fun f ↦ by
        rw [gramSchmidt_def]; exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
          rw [Submodule.starProjection_singleton, real_inner_comm]; rfl)
    simp_rw [hgs_eq]; refine (hw ⟨n, hn⟩).sub (tendsto_finsetSum _ fun i hi ↦ ?_)
    have hgs_i := ih i.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hi)) i.2
    exact ((hgs_i.inner (hw ⟨n, hn⟩)).div ((hgs_i.norm).pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hvLim)))).smul hgs_i
  exact ((hgs j.1 j.2).norm.inv₀
    (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j hvLim))).smul (hgs j.1 j.2)

private lemma gramSchmidtNormed_prefix_eq {p d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : Fin p → E}
    (horth : ∀ i j : Fin p, i.1 < d → j.1 < d → i ≠ j → ⟪w i, w j⟫_ℝ = 0)
    (hunit : ∀ i : Fin p, i.1 < d → ‖w i‖ = 1) (j : Fin p) (hj : j.1 < d) :
    gramSchmidtNormed ℝ w j = w j := by
  have hgs : ∀ n : ℕ, n < d → ∀ hn : n < p, gramSchmidt ℝ w ⟨n, hn⟩ = w ⟨n, hn⟩ := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
    intro hnd hnp; rw [gramSchmidt_def, Finset.sum_eq_zero fun i hi ↦ by
      have hi_lt : i.1 < n := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
      rw [ih i.1 hi_lt (hi_lt.trans hnd) i.2, Submodule.starProjection_singleton, real_inner_comm,
        horth ⟨n, hnp⟩ i hnd (hi_lt.trans hnd) (Fin.ne_of_gt hi_lt), zero_div, zero_smul], sub_zero]
  rw [gramSchmidtNormed, hgs j.1 hj j.2, hunit j hj]; simp

private lemma step_one_prefix_mem {N d p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hd : d + 1 ≤ N) (hdp : d ≤ p) {qLim' : Fin N → E}
    {vLim : Fin d → E} (hvLim : vLim = fun k ↦ qLim' ⟨k.1 + 1, by omega⟩ - qLim' (Fin.castLE hd 0))
    {bLim : OrthonormalBasis (Fin p) ℝ E}
    (hbLim_e : ∀ k : Fin d, bLim ⟨k.1, k.2.trans_le hdp⟩ = gramSchmidtNormed ℝ vLim k)
    {v : Fin d → E} (hv_indep : LinearIndependent ℝ v) {w : Fin p → E}
    (hw_lt : ∀ (a : Fin p) (ha : a.1 < d), w a = gramSchmidtNormed ℝ v ⟨a.1, ha⟩)
    {b : OrthonormalBasis (Fin p) ℝ E} (hb_eq : ∀ j : Fin p, b j = gramSchmidtNormed ℝ w j)
    {R : E ≃ₗᵢ[ℝ] E} (hR : R = b.equiv bLim (Equiv.refl (Fin p))) {qHat : Fin N → E}
    (hqHat0 : qHat (Fin.castLE hd 0) = qLim' (Fin.castLE hd 0))
    (hqHat_succ : ∀ i : Fin N, i.1 ≠ 0 → ∀ hi : i.1 - 1 < d,
      qHat i - qLim' (Fin.castLE hd 0) = R (v ⟨i.1 - 1, hi⟩))
    (i : Fin N) (hi : i.1 < d + 1) : qHat i ∈ affineSpan ℝ (qLim' '' {j : Fin N | j ≤ i}) := by
  let i₀N : Fin N := Fin.castLE hd 0
  have h0_mem : qLim' i₀N ∈ affineSpan ℝ (qLim' '' {j : Fin N | j ≤ i}) :=
    subset_affineSpan ℝ _ ⟨i₀N, Fin.mk_le_mk.mpr (Nat.zero_le _), rfl⟩
  rcases eq_or_ne i.1 0 with hi0 | hine
  · convert h0_mem using 1; rw [show i = i₀N from Fin.ext hi0]; exact hqHat0
  · have hid : i.1 - 1 < d := by omega
    have horth_κ := gramSchmidtNormed_orthonormal hv_indep
    have hR_e : ∀ k : Fin d, R (gramSchmidtNormed ℝ v k) = gramSchmidtNormed ℝ vLim k := fun k ↦ by
      have hgs_eq := gramSchmidtNormed_prefix_eq (w := w) (d := d)
        (fun a b ha hb hab ↦ by
          rw [hw_lt a ha, hw_lt b hb]
          exact horth_κ.2 fun h ↦ hab (Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)))
        (fun a ha ↦ by rw [hw_lt a ha]; exact horth_κ.1 _) ⟨k.1, k.2.trans_le hdp⟩ k.2
      rw [← hbLim_e k, show gramSchmidtNormed ℝ v k = b ⟨k.1, k.2.trans_le hdp⟩ by
        rw [hb_eq, hgs_eq, hw_lt ⟨k.1, k.2.trans_le hdp⟩ k.2]]
      simp [hR, OrthonormalBasis.equiv_apply]
    have hRv_mem : R (v ⟨i.1 - 1, hid⟩) ∈
        Submodule.span ℝ (gramSchmidtNormed ℝ vLim '' Set.Iic ⟨i.1 - 1, hid⟩) := by
      have hmap := Submodule.mem_map_of_mem (f := R.toLinearMap) (by
        rw [span_gramSchmidtNormed]; exact mem_span_gramSchmidt ℝ v le_rfl :
        v ⟨i.1 - 1, hid⟩ ∈ Submodule.span ℝ (gramSchmidtNormed ℝ v '' Set.Iic ⟨i.1 - 1, hid⟩))
      rw [Submodule.map_span, Set.image_image] at hmap; convert hmap using 2; ext y; simp [hR_e]
    have heLim_span : Submodule.span ℝ (gramSchmidtNormed ℝ vLim '' Set.Iic ⟨i.1 - 1, hid⟩) ≤
        vectorSpan ℝ (qLim' '' {j : Fin N | j ≤ i}) := by
      rw [Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩
      have hk_mem : gramSchmidtNormed ℝ vLim k ∈
          Submodule.span ℝ (gramSchmidtNormed ℝ vLim '' Set.Iic ⟨i.1 - 1, hid⟩) :=
        Submodule.subset_span ⟨k, hk, rfl⟩
      rw [span_gramSchmidtNormed vLim, span_gramSchmidt_Iic ℝ vLim] at hk_mem
      refine (Submodule.span_le.mpr ?_) hk_mem; rintro _ ⟨m, hm, rfl⟩; rw [hvLim]
      exact vsub_mem_vectorSpan ℝ ⟨⟨m.1 + 1, by omega⟩,
        Fin.mk_le_mk.mpr (by have hm_le : m.1 ≤ i.1 - 1 := hm; omega), rfl⟩
        ⟨i₀N, Fin.mk_le_mk.mpr (Nat.zero_le _), rfl⟩
    simpa using AffineSubspace.vadd_mem_of_mem_direction (show qHat i -ᵥ qLim' i₀N ∈
        (affineSpan ℝ (qLim' '' {j : Fin N | j ≤ i})).direction by
      rw [direction_affineSpan, vsub_eq_sub, hqHat_succ i hine hid]
      exact heLim_span hRv_mem) h0_mem

/-- Normalization step (i): given `q κ → qLim` in `E` with `configDim qLim = d` and `1 ≤ N`,
there exist a body permutation `σ`, shift `K₀`, linear isometries `R κ → id`, translations `c κ`,
and an orthonormal basis `bLim` with horizontal first `d` coordinates such that
`qHat κ j = R κ (q (κ + K₀) (σ j)) + c κ` converges to `qLim ∘ σ`, preserves `configDim` and
`IsCentralConfig`, and keeps body `i < d + 1` in `affineSpan ℝ ((qLim ∘ σ) '' {j | j ≤ i})`. -/
theorem exists_step_one_normalization {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hN : 1 ≤ N) {q : ℕ → Fin N → E}
    {qLim : Fin N → E} (hq : Tendsto q atTop (nhds qLim)) :
    ∃ (σ : Fin N ≃ Fin N) (K₀ : ℕ) (R : ℕ → (E ≃ₗᵢ[ℝ] E)) (c : ℕ → E) (qHat : ℕ → Fin N → E)
      (bLim : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E), configDim qLim + 1 ≤ N ∧
      (∀ κ j, qHat κ j = R κ (q (κ + K₀) (σ j)) + c κ) ∧ Tendsto qHat atTop (nhds (qLim ∘ σ)) ∧
      (∀ v : E, Tendsto (fun κ ↦ R κ v) atTop (nhds v)) ∧ (∀ κ (i : Fin N),
        i.1 < configDim qLim + 1 → qHat κ i ∈ affineSpan ℝ ((qLim ∘ σ) '' {j : Fin N | j ≤ i})) ∧
      (∀ κ, configDim (qHat κ) = configDim (q (κ + K₀))) ∧ (∀ κ m, totalMass m ≠ 0 →
        IsCentralConfig m (q (κ + K₀)) → IsCentralConfig (m ∘ σ) (qHat κ)) ∧
      (∀ hd : configDim qLim + 1 ≤ N,
        AffineIndependent ℝ (fun i : Fin (configDim qLim + 1) ↦ qLim (σ (Fin.castLE hd i))) ∧
        affineSpan ℝ (Set.range (fun i : Fin (configDim qLim + 1) ↦
          qLim (σ (Fin.castLE hd i)))) = affineSpan ℝ (Set.range qLim)) ∧
      (∀ v ∈ vectorSpan ℝ (Set.range (qLim ∘ σ)),
        ∀ c : Fin (Module.finrank ℝ E), configDim qLim ≤ c.1 → bLim.repr v c = 0) := by classical
  set d := configDim qLim; let p : ℕ := Module.finrank ℝ E
  obtain ⟨σ, hd, hLim_indep, hLim_span⟩ := exists_perm_affineIndependent_prefix hN qLim
  let qLim' := qLim ∘ σ; let q' : ℕ → Fin N → E := fun κ ↦ q κ ∘ σ
  let i₀N : Fin N := Fin.castLE hd 0
  have hcard_p : Module.finrank ℝ E = Fintype.card (Fin p) := by simp [p]
  have hq'_k : ∀ j, Tendsto (fun κ ↦ q' κ j) atTop (nhds (qLim' j)) := fun j ↦
    (continuous_apply (σ j)).continuousAt.tendsto.comp hq
  let vLim : Fin d → E := fun k ↦ qLim' ⟨k.1 + 1, by omega⟩ - qLim' i₀N
  have hvLim_indep : LinearIndependent ℝ vLim := ((affineIndependent_iff_linearIndependent_vsub ℝ
    (fun i : Fin (d + 1) ↦ qLim' (Fin.castLE hd i)) 0).mp hLim_indep).comp
    (fun k : Fin d ↦ (⟨Fin.succ k, Fin.succ_ne_zero k⟩ : {x : Fin (d + 1) // x ≠ 0}))
    fun _ _ h ↦ Fin.succ_injective _ (congrArg Subtype.val h)
  have hdp : d ≤ p := by simpa [d, configDim_def, p] using Submodule.finrank_le _
  let eLim := gramSchmidtNormed ℝ vLim; have heLim_orth := gramSchmidtNormed_orthonormal hvLim_indep
  let eLimPad : Fin p → E := fun j ↦ if hj : j.1 < d then eLim ⟨j.1, hj⟩ else 0
  have heLimPad_orth : Orthonormal ℝ (({j : Fin p | j.1 < d}).domRestrict eLimPad) :=
    ⟨fun ⟨j, hj⟩ ↦ by simpa [eLimPad, show j.1 < d from hj] using heLim_orth.1 ⟨j.1, hj⟩,
     fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
       simp only [Set.domRestrict_apply, eLimPad, show i.1 < d from hi, show j.1 < d from hj,
         ↓reduceDIte]
       exact heLim_orth.2 fun h ↦ hij (Subtype.ext (Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)))⟩
  obtain ⟨bLim, hbLim⟩ := heLimPad_orth.exists_orthonormalBasis_extension_of_card_eq hcard_p
  have hbLim_e : ∀ k : Fin d, bLim ⟨k.1, k.2.trans_le hdp⟩ = eLim k := fun k ↦ by
    simpa [eLimPad, k.2] using hbLim ⟨k.1, k.2.trans_le hdp⟩ k.2
  let v : ℕ → Fin d → E := fun κ k ↦ q' κ ⟨k.1 + 1, by omega⟩ - q' κ i₀N
  have hv_tend : ∀ k, Tendsto (fun κ ↦ v κ k) atTop (nhds (vLim k)) := fun k ↦
    (hq'_k ⟨k.1 + 1, by omega⟩).sub (hq'_k i₀N)
  have hev_indep : ∀ᶠ κ in atTop, LinearIndependent ℝ (v κ) := (tendsto_pi_nhds.mpr
    hv_tend).eventually ((isOpen_setOfPred_linearIndependent (𝕜 := ℝ)).mem_nhds hvLim_indep)
  let w : ℕ → Fin p → E := fun κ j ↦
    if hj : j.1 < d then gramSchmidtNormed ℝ (v κ) ⟨j.1, hj⟩ else bLim j
  have hw_tend : ∀ j, Tendsto (fun κ ↦ w κ j) atTop (nhds (bLim j)) := fun j ↦ by
    by_cases hj : j.1 < d
    exacts [by simpa [w, hj, hbLim_e ⟨j.1, hj⟩] using
      tendsto_gramSchmidt_of_linearIndependent hvLim_indep hv_tend ⟨j.1, hj⟩, by simp [w, hj]]
  have hgs_w : ∀ j, Tendsto (fun κ ↦ gramSchmidtNormed ℝ (w κ) j) atTop (nhds (bLim j)) :=
    fun j ↦ by
      simpa only [gramSchmidtNormed_prefix_eq (fun _ _ _ _ hij ↦ bLim.orthonormal.2 hij)
        (fun i _ ↦ bLim.orthonormal.1 i) j j.2] using
        tendsto_gramSchmidt_of_linearIndependent bLim.orthonormal.linearIndependent hw_tend j
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hev_indep.and (Filter.eventually_all.mpr fun j ↦
    ((show Tendsto (fun κ ↦ ‖gramSchmidtNormed ℝ (w κ) j‖) atTop (nhds 1) by
      simpa [bLim.orthonormal.1 j] using (hgs_w j).norm).eventually
      (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).mono
        fun _ h ↦ norm_ne_zero_iff.mp (by linarith)))
  let b : ℕ → OrthonormalBasis (Fin p) ℝ E := fun κ ↦
    gramSchmidtOrthonormalBasis hcard_p (w (κ + K₀))
  let R : ℕ → (E ≃ₗᵢ[ℝ] E) := fun κ ↦ (b κ).equiv bLim (Equiv.refl (Fin p))
  let c : ℕ → E := fun κ ↦ qLim' i₀N - R κ (q' (κ + K₀) i₀N)
  let qHat : ℕ → Fin N → E := fun κ j ↦ R κ (q' (κ + K₀) j) + c κ
  have hb_eq : ∀ κ j, b κ j = gramSchmidtNormed ℝ (w (κ + K₀)) j := fun κ j ↦
    gramSchmidtOrthonormalBasis_apply hcard_p ((hK₀ (κ + K₀) (by omega)).2 j)
  have hR_tend : ∀ x : E, Tendsto (fun κ ↦ R κ x) atTop (nhds x) := fun x ↦ by
    rw [show (fun κ ↦ R κ x) = fun κ ↦ ∑ j : Fin p, ⟪b κ j, x⟫_ℝ • bLim j from funext fun κ ↦ by
      conv_lhs => rw [← (b κ).sum_repr' x, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; simp [R, OrthonormalBasis.equiv_apply]]
    conv_rhs => rw [← bLim.sum_repr' x]
    exact tendsto_finsetSum Finset.univ fun j _ ↦ ((((hgs_w j).comp
      (tendsto_add_atTop_nat K₀)).congr (fun κ ↦ (hb_eq κ j).symm)).inner
        tendsto_const_nhds).smul tendsto_const_nhds
  have hR_seq : ∀ {u : ℕ → E} {uLim : E}, Tendsto u atTop (nhds uLim) →
      Tendsto (fun κ ↦ R κ (u κ)) atTop (nhds uLim) := fun {u uLim} hu ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp hu).add
      (tendsto_iff_norm_sub_tendsto_zero.mp (hR_tend uLim))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun κ ↦ ?_) (by simpa using h0)
    rw [show R κ (u κ) - uLim = R κ (u κ - uLim) + (R κ uLim - uLim) by simp [map_sub]]
    exact (norm_add_le _ _).trans_eq (by rw [(R κ).norm_map])
  have hqHat_tend : Tendsto qHat atTop (nhds qLim') := tendsto_pi_nhds.mpr fun j ↦ by
    rw [show (fun κ ↦ qHat κ j) = fun κ ↦ qLim' i₀N + R κ (q' (κ + K₀) j - q' (κ + K₀) i₀N) from
      funext fun κ ↦ by dsimp [qHat, c]; rw [map_sub]; abel]
    simpa [add_sub_cancel] using (tendsto_const_nhds (x := qLim' i₀N)).add (hR_seq
      (((hq'_k j).comp (tendsto_add_atTop_nat K₀)).sub
        ((hq'_k i₀N).comp (tendsto_add_atTop_nat K₀))))
  have hV_orth : ∀ u ∈ vectorSpan ℝ (Set.range qLim'),
      ∀ c : Fin p, d ≤ c.1 → bLim.repr u c = 0 := fun u hu c hc ↦ by
    have hspan_v : vectorSpan ℝ (Set.range qLim') ≤ Submodule.span ℝ (Set.range eLim) := by
      rw [← direction_affineSpan, σ.surjective.range_comp qLim, ← hLim_span, direction_affineSpan,
        vectorSpan_range_eq_span_range_vsub_right ℝ _ 0, Submodule.span_le]
      rintro _ ⟨i, rfl⟩; rcases eq_or_ne i.1 0 with hi0 | hine
      · rw [show i = 0 from Fin.ext hi0]; simp
      · have hid : i.1 - 1 < d := by omega
        have hv_mem : vLim ⟨i.1 - 1, hid⟩ ∈ Submodule.span ℝ (Set.range eLim) := by
          rw [← Set.image_univ (f := eLim), show eLim = gramSchmidtNormed ℝ vLim from rfl,
            span_gramSchmidtNormed]; exact Submodule.span_mono (Set.image_mono (Set.subset_univ _))
            (mem_span_gramSchmidt ℝ vLim (le_refl (⟨i.1 - 1, hid⟩ : Fin d)))
        simpa [vLim, qLim', i₀N, show (⟨(i.1 - 1) + 1, by omega⟩ : Fin N) = Fin.castLE hd i from
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hine))] using hv_mem
    refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun r _ _ ha ↦ by simp [ha]) (hspan_v hu)
    rw [← hk, ← hbLim_e k, bLim.repr_apply_apply]
    exact bLim.orthonormal.2 fun heq ↦ by have := congrArg Fin.val heq; simp only at this; omega
  refine ⟨σ, K₀, R, c, qHat, bLim, hd, fun _ _ ↦ rfl, hqHat_tend, hR_tend, ?_, fun κ ↦ by
    rw [show qHat κ = fun j ↦ (R κ).toLinearIsometry (q (κ + K₀) (σ j)) + c κ from rfl,
      configDim_add_const, show (fun j ↦ (R κ).toLinearIsometry (q (κ + K₀) (σ j))) =
        (R κ).toLinearIsometry ∘ (q (κ + K₀) ∘ σ) from rfl,
      configDim_comp_linearIsometry, configDim_comp_equiv], fun κ m hm_ne hcc ↦ ?_,
    fun _ ↦ ⟨hLim_indep, hLim_span⟩, hV_orth⟩
  · intro κ i hi
    exact step_one_prefix_mem hd hdp rfl hbLim_e (hK₀ (κ + K₀) (by omega)).1
      (fun a ha ↦ dite_eq_left ha) (hb_eq κ) rfl (by simp [qHat, c, i₀N])
      (fun j hjne hid ↦ by
        simp only [qHat, c, v, q', Function.comp_apply, map_sub, i₀N]
        rw [show (⟨j.1 - 1 + 1, by omega⟩ : Fin N) = j from
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hjne))]; abel) i hi
  · have hMσ : totalMass (m ∘ σ) ≠ 0 := by rwa [totalMass_comp_equiv]
    rwa [show qHat κ = fun j ↦ (R κ).toLinearIsometry (q (κ + K₀) (σ j)) + c κ from rfl,
      isCentralConfig_add_const_iff hMσ (c κ), show (fun j ↦ (R κ).toLinearIsometry
        (q (κ + K₀) (σ j))) = (R κ).toLinearIsometry ∘ (q (κ + K₀) ∘ σ) from rfl,
      isCentralConfig_comp_linearIsometry_iff, isCentralConfig_comp_equiv_iff]

private noncomputable def flipCoord {p : ℕ} (c₀ : Fin p) :
    EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
  { toFun := fun x ↦ WithLp.toLp 2 fun c ↦ if c = c₀ then -x c else x c
    invFun := fun x ↦ WithLp.toLp 2 fun c ↦ if c = c₀ then -x c else x c
    left_inv := fun x ↦ by ext c; by_cases hc : c = c₀ <;> simp [hc]
    right_inv := fun x ↦ by ext c; by_cases hc : c = c₀ <;> simp [hc]
    map_add' := fun x y ↦ by ext c; by_cases hc : c = c₀ <;> simp [hc, add_comm]
    map_smul' := fun r x ↦ by ext c; by_cases hc : c = c₀ <;> simp [hc]
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun c _ ↦ by by_cases hc : c = c₀ <;> simp [hc] }

/-- Limit stability of `IsCentralConfigWith` when `qLim` is collision-free and `totalMass ≠ 0`. -/
lemma isCentralConfigWith_of_tendsto {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ → Fin N → ℝ} {q : ℕ → Fin N → E} {lam : ℕ → ℝ}
    {mLim : Fin N → ℝ} {qLim : Fin N → E} {lamLim : ℝ} (hm : Tendsto m atTop (nhds mLim))
    (hq : Tendsto q atTop (nhds qLim)) (hlam : Tendsto lam atTop (nhds lamLim))
    (hm_ne : ∀ κ, totalMass (m κ) ≠ 0) (hmLim_ne : totalMass mLim ≠ 0) (hcol : IsCollisionFree qLim)
    (hcc : ∀ κ, IsCentralConfigWith (m κ) (q κ) (lam κ)) :
    IsCentralConfigWith mLim qLim lamLim := by
  rw [isCentralConfigWith_iff_pairwise hmLim_ne]; refine ⟨hcol, fun k ↦ ?_⟩
  have hM : Tendsto (fun κ ↦ totalMass (m κ)) atTop (nhds (totalMass mLim)) := by
    simp only [totalMass_def]
    exact tendsto_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).continuousAt.tendsto.comp hm
  refine tendsto_nhds_unique (tendsto_finsetSum (Finset.univ.erase k) fun j hj ↦ ?_)
    ((tendsto_const_nhds (f := atTop)).congr' (Eventually.of_forall fun κ ↦
      (((isCentralConfigWith_iff_pairwise (hm_ne κ)).mp (hcc κ)).2 k).symm))
  have hq_k := (continuous_apply k).continuousAt.tendsto.comp hq
  have hq_j := (continuous_apply j).continuousAt.tendsto.comp hq
  exact (((continuous_apply j).continuousAt.tendsto.comp hm).mul ((tendsto_const_nhds.div
    (((hq_k.sub hq_j).norm).pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (hcol.ne (Finset.mem_erase.mp hj).1.symm))))).sub
        (hlam.div hM hmLim_ne))).smul (hq_j.sub hq_k)

private lemma exists_pigeonhole_positive_vertical_coord {N d p : ℕ} (hN : 1 ≤ N) (hdp : d < p)
    {qBar : ℕ → Fin N → EuclideanSpace ℝ (Fin p)} (hqBar_dim : ∀ κ, d < configDim (qBar κ))
    (hqBar_horiz : ∀ κ (i : Fin N) (c : Fin p), i.1 < d + 1 → d ≤ c.1 → qBar κ i c = 0) :
    ∃ (j₀ : Fin N) (c₀ : Fin p) (Ψ : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p)),
      d + 1 ≤ j₀.1 ∧ d ≤ c₀.1 ∧
      (∀ x : EuclideanSpace ℝ (Fin p), (∀ c, d ≤ c.1 → x c = 0) → ∀ c, d ≤ c.1 → Ψ x c = 0) ∧
      {κ | 0 < Ψ (qBar κ j₀) c₀}.Infinite := by
  have : NeZero N := ⟨by omega⟩
  have hex_nz : ∀ κ, ∃ pair : Fin N × Fin p, d ≤ pair.2.1 ∧ qBar κ pair.1 pair.2 ≠ 0 := fun κ ↦ by
    by_contra h; push Not at h
    let pr : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] (Fin d → ℝ) :=
      LinearMap.pi fun k ↦ (EuclideanSpace.proj ⟨k.1, k.2.trans hdp⟩).toLinearMap
    have hvan : ∀ x ∈ vectorSpan ℝ (Set.range (qBar κ)), ∀ c : Fin p, d ≤ c.1 → x c = 0 := by
      intro x hx c hc; rw [vectorSpan_range_eq_span_range_vsub_right ℝ (qBar κ) 0] at hx
      exact Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ by rw [← hj]; simp [h (j, c) hc, h (0, c) hc])
        (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hx
    have hinj : Function.Injective (pr.domRestrict (vectorSpan ℝ (Set.range (qBar κ)))) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨x, hx⟩ hx0; ext c
      exact if hc : c.1 < d then congr_fun (LinearMap.mem_ker.mp hx0) ⟨c.1, hc⟩
        else hvan x hx c (Nat.le_of_not_lt hc)
    have hle := (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Module.finrank_fin_fun ℝ)
    rw [← configDim_def] at hle; exact (hqBar_dim κ).not_ge hle
  choose fpair hfpair using hex_nz; obtain ⟨⟨j₀, c₀⟩, hinf⟩ := Finite.exists_infinite_fiber fpair
  have hc₀_ge : d ≤ c₀.1 := by
    obtain ⟨κ, hκ⟩ := hinf.nonempty; have := (hfpair κ).1; rwa [hκ] at this
  have hS_nz_inf : {κ | qBar κ j₀ c₀ ≠ 0}.Infinite := (Set.infinite_coe_iff.mp hinf).mono
    fun κ hκ ↦ by have hk := (hfpair κ).2; rwa [show fpair κ = (j₀, c₀) from hκ] at hk
  have hj₀_ge : d + 1 ≤ j₀.1 := by_contra fun hj_lt ↦
    let ⟨κ, hκ⟩ := hS_nz_inf.nonempty; hκ (hqBar_horiz κ j₀ c₀ (Nat.lt_of_not_ge hj_lt) hc₀_ge)
  rw [show {κ | qBar κ j₀ c₀ ≠ 0} = {κ | 0 < qBar κ j₀ c₀} ∪ {κ | qBar κ j₀ c₀ < 0} by
    ext κ; exact ne_iff_lt_or_gt.trans or_comm, Set.infinite_union] at hS_nz_inf
  obtain ⟨Ψ, hΨ_fix, hS_inf⟩ : ∃ Ψ : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p),
      (∀ x : EuclideanSpace ℝ (Fin p), (∀ c, d ≤ c.1 → x c = 0) → ∀ c, d ≤ c.1 → Ψ x c = 0) ∧
      {κ | 0 < Ψ (qBar κ j₀) c₀}.Infinite :=
    hS_nz_inf.elim (fun hpos ↦ ⟨LinearIsometryEquiv.refl ℝ _, fun _ hx ↦ hx, hpos⟩) fun hneg ↦
      ⟨flipCoord c₀, fun x hx c hc ↦ by dsimp [flipCoord]; split_ifs <;> simp [hx c hc],
        hneg.mono fun κ hκ ↦ by simpa [flipCoord] using hκ⟩
  exact ⟨j₀, c₀, Ψ, hj₀_ge, hc₀_ge, hΨ_fix, hS_inf⟩

/-- Combined normalization (steps (i) & (ii) and pigeonhole): given central configurations
`(m κ, q κ, lam κ) → (mLim, qLim, lamLim)` with `IsCollisionFree qLim` and
`configDim qLim < configDim (q κ)`, reindexing, rotating, translating, rescaling to `λ = M`, and
extracting a subsequence yields `qSeq κ → qLim'` in `ℝ^p` (`p = dim E`) keeping the first `d + 1`
bodies horizontal (`∀ c ≥ d, x c = 0`), `qLim'` horizontal, and `qSeq κ ⟨N - 1, _⟩ c₀ > 0`. -/
theorem exists_normalized_centralConfig_seq {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hN : 1 ≤ N) {m : ℕ → Fin N → ℝ}
    {lam : ℕ → ℝ} {q : ℕ → Fin N → E} {mLim : Fin N → ℝ} {lamLim : ℝ} {qLim : Fin N → E}
    (hm_pos : ∀ κ i, 0 < m κ i) (hmLim_pos : ∀ i, 0 < mLim i) (hm : Tendsto m atTop (nhds mLim))
    (hlam : Tendsto lam atTop (nhds lamLim)) (hq : Tendsto q atTop (nhds qLim))
    (hcc : ∀ κ, IsCentralConfigWith (m κ) (q κ) (lam κ)) (hcolLim : IsCollisionFree qLim)
    (hdim_lt : ∀ κ, configDim qLim < configDim (q κ)) :
    ∃ (σ : Fin N ≃ Fin N) (Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (rLim : ℝ)
      (cLim : E) (mSeq : ℕ → Fin N → ℝ)
      (qSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (mLim' : Fin N → ℝ)
      (qLim' : Fin N → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (c₀ : Fin (Module.finrank ℝ E)),
      configDim qLim + 2 ≤ N ∧ configDim qLim < Module.finrank ℝ E ∧ 0 < rLim ∧
      configDim qLim ≤ c₀.1 ∧ mLim' = mLim ∘ σ ∧ (∀ j, qLim' j = Φ (rLim • (qLim (σ j) - cLim))) ∧
      (∀ i, 0 < mLim' i) ∧ (∀ κ i, 0 < mSeq κ i) ∧ Tendsto mSeq atTop (nhds mLim') ∧
      Tendsto qSeq atTop (nhds qLim') ∧
      (∀ κ, IsCentralConfigWith (mSeq κ) (qSeq κ) (totalMass (mSeq κ))) ∧
      IsCentralConfigWith mLim' qLim' (totalMass mLim') ∧ (∀ hd1 : configDim qLim + 1 ≤ N,
        AffineIndependent ℝ (fun i : Fin (configDim qLim + 1) ↦ qLim' (Fin.castLE hd1 i)) ∧
        affineSpan ℝ (Set.range (fun i : Fin (configDim qLim + 1) ↦ qLim' (Fin.castLE hd1 i))) =
          affineSpan ℝ (Set.range qLim')) ∧ (∀ κ (i : Fin N) (c : Fin (Module.finrank ℝ E)),
        i.1 < configDim qLim + 1 → configDim qLim ≤ c.1 → qSeq κ i c = 0) ∧
      (∀ j (c : Fin (Module.finrank ℝ E)), configDim qLim ≤ c.1 → qLim' j c = 0) ∧
      (∀ κ (hN2 : 2 ≤ N), 0 < qSeq κ ⟨N - 1, by omega⟩ c₀) := by classical
  have : NeZero N := ⟨by omega⟩; set d := configDim qLim; set p := Module.finrank ℝ E
  have hd2 : d + 2 ≤ N := by have := configDim_le_card_sub_one (q 0); have := hdim_lt 0; omega
  have hdp : d < p := (hdim_lt 0).trans_le (by rw [configDim_def]; exact Submodule.finrank_le _)
  have hMLim_pos : 0 < totalMass mLim := totalMass_pos hN hmLim_pos
  have hlamLim_pos : 0 < lamLim := IsCentralConfigWith.lam_pos hmLim_pos (by omega)
    (isCentralConfigWith_of_tendsto hm hq hlam (fun κ ↦ (totalMass_pos hN (hm_pos κ)).ne')
      hMLim_pos.ne' hcolLim hcc)
  obtain ⟨σ₁, K₀, R₁, c₁, qHat, bLim, _, hqHat_eq, hqHat_tend, _, hprefix, hdim_qHat, _,
    hstep_aff, hV₀_orth⟩ := exists_step_one_normalization hN hq
  let qLim₁ := qLim ∘ σ₁; let m₁ : ℕ → Fin N → ℝ := fun κ ↦ m (κ + K₀) ∘ σ₁; let mLim₁ := mLim ∘ σ₁
  have hm₁_pos : ∀ κ i, 0 < m₁ κ i := fun κ i ↦ hm_pos (κ + K₀) (σ₁ i)
  have hM₁_pos : ∀ κ, 0 < totalMass (m₁ κ) := fun κ ↦ totalMass_pos hN (hm₁_pos κ)
  have hM₁_lim_pos : 0 < totalMass mLim₁ := by rw [totalMass_comp_equiv]; exact hMLim_pos
  have hlam₁_pos : ∀ κ, 0 < lam (κ + K₀) := fun κ ↦
    IsCentralConfigWith.lam_pos (hm_pos (κ + K₀)) (by omega) (hcc (κ + K₀))
  let r : ℕ → ℝ := fun κ ↦ (lam (κ + K₀) / totalMass (m₁ κ)) ^ ((1 : ℝ) / 3)
  let rLim : ℝ := (lamLim / totalMass mLim₁) ^ ((1 : ℝ) / 3)
  have hr_pos : ∀ κ, 0 < r κ := fun κ ↦ Real.rpow_pos_of_pos (div_pos (hlam₁_pos κ) (hM₁_pos κ)) _
  have hrLim_pos : 0 < rLim := Real.rpow_pos_of_pos (div_pos hlamLim_pos hM₁_lim_pos) _
  have hm₁_tend : Tendsto m₁ atTop (nhds mLim₁) := tendsto_pi_nhds.mpr fun i ↦
    (continuous_apply (σ₁ i)).continuousAt.tendsto.comp (hm.comp (tendsto_add_atTop_nat K₀))
  have hr_tend : Tendsto r atTop (nhds rLim) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl (div_pos hlamLim_pos hM₁_lim_pos).ne')).tendsto.comp
      ((hlam.comp (tendsto_add_atTop_nat K₀)).div (by
        simp only [totalMass_def]; exact tendsto_finsetSum Finset.univ fun i _ ↦
          (continuous_apply i).continuousAt.tendsto.comp hm₁_tend) hM₁_lim_pos.ne')
  let qBar : ℕ → Fin N → EuclideanSpace ℝ (Fin p) := fun κ j ↦
    bLim.repr (r κ • (qHat κ j - qLim₁ 0))
  let qLimBar : Fin N → EuclideanSpace ℝ (Fin p) := fun j ↦ bLim.repr (rLim • (qLim₁ j - qLim₁ 0))
  have hqBar_tend : Tendsto qBar atTop (nhds qLimBar) := tendsto_pi_nhds.mpr fun j ↦
    bLim.repr.continuous.continuousAt.tendsto.comp (hr_tend.smul
      (((continuous_apply j).continuousAt.tendsto.comp hqHat_tend).sub tendsto_const_nhds))
  have hcc_qBar : ∀ κ, IsCentralConfigWith (m₁ κ) (qBar κ) (totalMass (m₁ κ)) := fun κ ↦ by
    have h3 : IsCentralConfigWith (m₁ κ) (qHat κ) (lam (κ + K₀)) := by
      convert (isCentralConfigWith_add_const_iff (hM₁_pos κ).ne' (c₁ κ)).mpr
        ((isCentralConfigWith_comp_linearIsometry_iff (R₁ κ).toLinearIsometry).mpr
          ((isCentralConfigWith_comp_equiv_iff σ₁).mpr (hcc (κ + K₀)))) using 1
      ext j; exact hqHat_eq κ j
    have hpow : r κ ^ (3 : ℕ) * totalMass (m₁ κ) = lam (κ + K₀) := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos (hlam₁_pos κ) (hM₁_pos κ)).le]
      norm_num; exact div_mul_cancel₀ _ (hM₁_pos κ).ne'
    exact (isCentralConfigWith_comp_linearIsometry_iff bLim.repr.toLinearIsometry).mpr
      ((isCentralConfigWith_smul_iff (hr_pos κ)).mpr (by simpa [sub_eq_add_neg, hpow] using
        (isCentralConfigWith_add_const_iff (hM₁_pos κ).ne' (-qLim₁ 0)).mpr h3))
  have hqBar_horiz : ∀ κ (i : Fin N) (c : Fin p), i.1 < d + 1 → d ≤ c.1 → qBar κ i c = 0 :=
    fun κ i c hi hc ↦ hV₀_orth _ (Submodule.smul_mem _ (r κ)
      (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
        (affineSpan_mono ℝ (Set.image_subset_range _ _) (hprefix κ i hi))
        (subset_affineSpan ℝ _ (Set.mem_range_self 0)))) c hc
  have hqLimBar_horiz : ∀ j (c : Fin p), d ≤ c.1 → qLimBar j c = 0 := fun j c hc ↦
    hV₀_orth _ (Submodule.smul_mem _ rLim
      (vsub_mem_vectorSpan ℝ (Set.mem_range_self j) (Set.mem_range_self 0))) c hc
  obtain ⟨j₀, c₀, Ψ, hj₀_ge, hc₀_ge, hΨ_fix, hS_inf⟩ :=
    exists_pigeonhole_positive_vertical_coord hN hdp (fun κ ↦ by
      rw [show qBar κ = bLim.repr.toLinearIsometry ∘ (r κ • fun j ↦ qHat κ j + (-qLim₁ 0)) from
          funext fun _ ↦ by simp [qBar, sub_eq_add_neg],
        configDim_comp_linearIsometry, configDim_smul_ne_zero (hr_pos κ).ne', configDim_add_const,
        hdim_qHat κ]; exact hdim_lt (κ + K₀)) hqBar_horiz
  let σ₂ : Fin N ≃ Fin N := Equiv.swap j₀ ⟨N - 1, by omega⟩; let σ := σ₂.trans σ₁
  let φ : ℕ → ℕ := Nat.nth (fun κ ↦ 0 < Ψ (qBar κ j₀) c₀)
  have hφ_tend : Tendsto φ atTop atTop := (Nat.nth_strictMono hS_inf).tendsto_atTop
  let mSeq : ℕ → Fin N → ℝ := fun κ ↦ m₁ (φ κ) ∘ σ₂
  let qSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin p) := fun κ j ↦ Ψ (qBar (φ κ) (σ₂ j))
  let mLim' := mLim ∘ σ; let qLim' : Fin N → EuclideanSpace ℝ (Fin p) := fun j ↦ Ψ (qLimBar (σ₂ j))
  have hmSeq_tend : Tendsto mSeq atTop (nhds mLim') := tendsto_pi_nhds.mpr fun j ↦
    (continuous_apply (σ₁ (σ₂ j))).continuousAt.tendsto.comp
      (hm.comp ((tendsto_add_atTop_nat K₀).comp hφ_tend))
  have hqSeq_tend : Tendsto qSeq atTop (nhds qLim') := tendsto_pi_nhds.mpr fun j ↦
    Ψ.continuous.continuousAt.tendsto.comp
      ((continuous_apply (σ₂ j)).continuousAt.tendsto.comp (hqBar_tend.comp hφ_tend))
  have hmSeq_pos : ∀ κ i, 0 < mSeq κ i := fun κ i ↦ hm₁_pos (φ κ) (σ₂ i)
  have hcc_seq : ∀ κ, IsCentralConfigWith (mSeq κ) (qSeq κ) (totalMass (mSeq κ)) := fun κ ↦ by
    have h1 := (isCentralConfigWith_comp_equiv_iff σ₂).mpr (hcc_qBar (φ κ))
    rw [← totalMass_comp_equiv σ₂ _] at h1
    exact (isCentralConfigWith_comp_linearIsometry_iff Ψ.toLinearIsometry).mpr h1
  have hcc_lim' : IsCentralConfigWith mLim' qLim' (totalMass mLim') :=
    isCentralConfigWith_of_tendsto hmSeq_tend hqSeq_tend (by
      simp only [totalMass_def]; exact tendsto_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).continuousAt.tendsto.comp hmSeq_tend)
      (fun κ ↦ (totalMass_pos hN (hmSeq_pos κ)).ne')
      (by rw [show mLim' = mLim ∘ σ from rfl, totalMass_comp_equiv]; exact hMLim_pos.ne') (by
      rw [show qLim' = (bLim.repr.trans Ψ).toLinearIsometry ∘
          (rLim • fun j ↦ qLim (σ j) + (-qLim₁ 0)) from funext fun j ↦ by
          simp [qLim', qLimBar, qLim₁, σ, sub_eq_add_neg],
        isCollisionFree_comp_linearIsometry_iff, isCollisionFree_smul_iff hrLim_pos.ne',
        isCollisionFree_add_const_iff]
      change IsCollisionFree (qLim ∘ σ); rwa [isCollisionFree_comp_equiv_iff]) hcc_seq
  have hσ₂_fix : ∀ i : Fin N, i.1 < d + 1 → σ₂ i = i := fun i hi ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have hv := congrArg Fin.val h; omega)
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
  refine ⟨σ, bLim.repr.trans Ψ, rLim, qLim₁ 0, mSeq, qSeq, mLim', qLim', c₀, hd2, hdp, hrLim_pos,
    hc₀_ge, rfl, fun j ↦ by simp [qLim', qLimBar, qLim₁, σ], fun i ↦ hmLim_pos (σ i), hmSeq_pos,
    hmSeq_tend, hqSeq_tend, hcc_seq, hcc_lim', ?_, fun κ i c hi hc ↦ (by
      simp only [qSeq, hσ₂_fix i hi]
      exact hΨ_fix (qBar (φ κ) i) (fun c' hc' ↦ hqBar_horiz (φ κ) i c' hi hc') c hc),
    fun j c hc ↦ hΨ_fix (qLimBar (σ₂ j)) (fun c' hc' ↦ hqLimBar_horiz (σ₂ j) c' hc') c hc,
    fun κ _ ↦ by simpa [qSeq, σ₂] using Nat.nth_mem_of_infinite hS_inf κ⟩
  intro hd1'; obtain ⟨hind₁, hspan₁⟩ := hstep_aff hd1'
  let e : E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin p) := ((AffineEquiv.vaddConst ℝ (-qLim₁ 0)).trans
    (LinearEquiv.smulOfNeZero ℝ E rLim hrLim_pos.ne').toAffineEquiv).trans
    (bLim.repr.trans Ψ).toLinearEquiv.toAffineEquiv
  have he_apply : ∀ v : E, e v = Ψ (bLim.repr (rLim • (v - qLim₁ 0))) := fun v ↦ by
    simp [e, sub_eq_add_neg]
  have hqLim'_pre : (fun i : Fin (d + 1) ↦ qLim' (Fin.castLE hd1' i)) =
      fun i ↦ e (qLim (σ₁ (Fin.castLE hd1' i))) := funext fun i ↦ by
    simp [qLim', qLimBar, he_apply, hσ₂_fix (Fin.castLE hd1' i) i.2, qLim₁]
  refine ⟨hqLim'_pre ▸ (e.affineIndependent_iff).mpr hind₁, SetLike.coe_injective ?_⟩
  have hcoe := congrArg (SetLike.coe : AffineSubspace ℝ (EuclideanSpace ℝ (Fin p)) → Set _)
    (congrArg (AffineSubspace.map e.toAffineMap) hspan₁)
  rw [hqLim'_pre, show Set.range (fun i : Fin (d + 1) ↦ e (qLim (σ₁ (Fin.castLE hd1' i)))) =
      e.toAffineMap '' Set.range (fun i ↦ qLim (σ₁ (Fin.castLE hd1' i))) from Set.range_comp e _,
    show Set.range qLim' = e.toAffineMap '' Set.range qLim from by
      ext y; simp only [Set.mem_range, Set.mem_image, qLim', qLimBar, qLim₁,
        AffineEquiv.coe_toAffineMap, he_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨qLim (σ₁ (σ₂ j)), ⟨_, rfl⟩, hj⟩,
        fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨σ₂.symm (σ₁.symm j), by simpa using hj⟩⟩]
  simpa only [AffineSubspace.coe_map, AffineSubspace.map_span] using hcoe

end Dynamics

/-! ### 2. Hampton–Moeckel Puiseux Curve Selection -/

section SemialgebraicPuiseuxHelpers
open MvPolynomial

private lemma eventually_nhdsGT_pos_iff {P : ℝ → Prop} :
    (∀ᶠ t : ℝ in 𝓝[>] 0, P t) ↔ ∃ δ > 0, ∀ ⦃t : ℝ⦄, 0 < t → t < δ → P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun t ht0 htd ↦ h (by simpa [Real.dist_eq, abs_of_pos ht0]) ht0⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun t htd ht0 ↦
      h ht0 (by simpa [Real.dist_eq, abs_of_pos (Set.mem_Ioi.mp ht0)] using htd)⟩⟩

private lemma tendsto_pow_nhdsGT_pos {k : ℕ} (hk : 0 < k) :
    Tendsto (fun ε : ℝ ↦ ε ^ k) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_pow k).tendsto' 0 0 (zero_pow hk.ne')).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hε ↦ pow_pos hε k)

private lemma vanish_ball_of_eventually_nhdsGT {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    (hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 R)) (hF_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, F (t : ℂ) = 0)
    {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) R) : F ε = 0 :=
  hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 R).isPreconnected
    (Metric.mem_ball_self hR) ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht ↦
        Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne')).frequently hF_ev.frequently) hε

/-- Simultaneous Puiseux curve selection for a finite product of coordinates in a semialgebraic
set whose `t`-fibers over `(0, δ)` are nonempty. -/
theorem exists_puiseux_pi_of_semialgebraic {α : Type*} [Finite α] :
    ∀ {S : Set ((Unit ⊕ α) → ℝ)}, TauCeti.IsSemialgebraic S →
      (∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y : α → ℝ, Sum.elim (fun _ ↦ t) y ∈ S) →
      ∃ y : α → ℝ → ℝ, (∀ j, Real.IsPuiseuxAtZero (y j)) ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, Sum.elim (fun _ ↦ t) (fun j ↦ y j t) ∈ S := by classical
  induction α using Finite.induction_empty_option with
  | of_equiv e ih =>
      intro S hS hex; let eS := Equiv.sumCongr (Equiv.refl Unit) e
      obtain ⟨y, hy_pui, hy_ev⟩ := ih (hS.preimage_comp eS.symm) (hex.mono fun t ⟨y, hy⟩ ↦
        ⟨y ∘ e, by rw [Set.mem_preimage]; convert hy using 1; ext (u | b) <;> simp [eS]⟩)
      refine ⟨fun b ↦ y (e.symm b), fun _ ↦ hy_pui _, hy_ev.mono fun t ht ↦ ?_⟩
      rw [Set.mem_preimage] at ht; convert ht using 1; ext (u | b) <;> simp [eS]
  | h_empty =>
      intro S _ hex; refine ⟨isEmptyElim, isEmptyElim, hex.mono fun t ⟨_, hy⟩ ↦ ?_⟩
      convert hy using 1; ext (u | a); exacts [rfl, a.elim]
  | @h_option α _ ih =>
      intro S hS hex; let e : (Unit ⊕ α) ⊕ Unit ≃ Unit ⊕ Option α :=
        { toFun := Sum.elim (Sum.map id some) (fun _ ↦ Sum.inr none)
          invFun := Sum.elim (fun u ↦ Sum.inl (Sum.inl u))
            fun o ↦ Option.casesOn o (Sum.inr ()) fun a ↦ Sum.inl (Sum.inr a)
          left_inv := by rintro ((u | a) | ⟨⟩) <;> rfl
          right_inv := by rintro (u | (_ | a)) <;> rfl }
      have hS_r := hS.preimage_comp e.symm
      obtain ⟨y', hy'_pui, hy'_ev⟩ := ih hS_r.setOf_exists_sumElim (hex.mono fun t ⟨y, hy⟩ ↦
        ⟨y ∘ some, fun _ ↦ y none, by
          rw [Set.mem_preimage]; convert hy using 1; ext (u | (_ | a)) <;> rfl⟩)
      have : Fintype (Unit ⊕ α) := Fintype.ofFinite _
      let eF := Fintype.equivFin (Unit ⊕ α); let eD := eF.symm.sumCongr (Equiv.refl Unit)
      let g : Fin (Fintype.card (Unit ⊕ α)) → ℝ → ℝ := fun i t ↦
        match eF.symm i with | .inl () => t | .inr a => y' a t
      have hg_pui : ∀ i, Real.IsPuiseuxAtZero (g i) := fun i ↦ by
        dsimp only [g]; rcases eF.symm i with ⟨⟩ | a; exacts [Real.isPuiseuxAtZero_id, hy'_pui a]
      obtain ⟨yN, hyN_pui, hyN_ev⟩ := Real.exists_puiseux_witness_of_semialgebraic
        (hS_r.preimage_comp eD.symm) hg_pui (hy'_ev.mono fun t ⟨yN, hyN⟩ ↦ ⟨yN (), by
          simp only [Set.mem_preimage] at hyN ⊢; convert hyN using 1
          ext (u | (_ | a)) <;> simp [e, eD, g]⟩)
      refine ⟨fun o ↦ Option.casesOn o yN y', fun o ↦ Option.casesOn o hyN_pui hy'_pui,
        hyN_ev.mono fun t ht ↦ ?_⟩
      simp only [Set.mem_preimage] at ht; convert ht using 1; ext (u | (_ | a)) <;> simp [e, eD, g]

private lemma exists_complexification_single {u : ℝ → ℝ} (hu : AnalyticAt ℝ u 0) :
    ∃ r > (0 : ℝ), ∃ U : ℂ → ℂ,
      AnalyticOnNhd ℂ U (Metric.ball 0 r) ∧ (∀ x : ℝ, |x| < r → U x = u x) := by
  obtain ⟨r, hr, F, hF_an, hF_real, _⟩ := (hu.comp_of_eq
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).analyticAt 0) rfl
    : AnalyticAt ℝ (fun x : Unit → ℝ ↦ u (x ())) 0).exists_complexification
  exact ⟨r, hr, fun z ↦ F (fun _ ↦ z), fun z hz ↦
    (hF_an _ (by simpa [Metric.mem_ball, dist_eq_norm, Pi.norm_def] using hz)).comp
      ((ContinuousLinearMap.pi fun _ : Unit ↦ ContinuousLinearMap.id ℂ ℂ).analyticAt z),
    fun x hx ↦ by
      simpa using hF_real (fun _ ↦ x)
        (by simpa [Metric.mem_ball, dist_eq_norm, Pi.norm_def, Real.norm_eq_abs] using hx)⟩

/-- Simultaneous complexification of a finite family of real-analytic functions at `0` on a
common complex disk `Metric.ball 0 R`. -/
theorem exists_complexification_pi {ι : Type*} [Finite ι] {u : ι → ℝ → ℝ}
    (hu : ∀ j, AnalyticAt ℝ (u j) 0) : ∃ R > (0 : ℝ), ∃ U : ι → ℂ → ℂ,
      (∀ j, AnalyticOnNhd ℂ (U j) (Metric.ball 0 R)) ∧ (∀ j (x : ℝ), |x| < R → U j x = u j x) := by
  classical have : Fintype ι := Fintype.ofFinite ι; rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, one_pos, isEmptyElim, isEmptyElim, isEmptyElim⟩
  · choose r hr U hU_an hU_real using fun j ↦ exists_complexification_single (hu j)
    exact ⟨Finset.univ.inf' Finset.univ_nonempty r, (Finset.lt_inf'_iff _).mpr fun j _ ↦ hr j, U,
      fun j ↦ (hU_an j).mono (Metric.ball_subset_ball (Finset.inf'_le r (Finset.mem_univ j))),
      fun j x hx ↦ hU_real j x (lt_of_lt_of_le hx (Finset.inf'_le r (Finset.mem_univ j)))⟩

private lemma fin_or_compl_fin_union {α : Type*} {A B : Set α}
    (hA : A.Finite ∨ Aᶜ.Finite) (hB : B.Finite ∨ Bᶜ.Finite) :
    (A ∪ B).Finite ∨ (A ∪ B)ᶜ.Finite := by
  rcases hA with hA | hA <;> rcases hB with hB | hB
  exacts [Or.inl (hA.union hB), Or.inr (Set.compl_union A B ▸ hB.subset Set.inter_subset_right),
    Or.inr (Set.compl_union A B ▸ hA.subset Set.inter_subset_left),
    Or.inr (Set.compl_union A B ▸ hA.subset Set.inter_subset_left)]

private lemma proj_cofinite_of_dominant {r : ℕ} {ι : Type*} [Finite ι]
    (f : ι → MvPolynomial (Fin r) ℂ) (l : Fin r) (hdom : ∀ p : Polynomial ℂ, (∀ x : Fin r → ℂ,
      ((∀ j, x j ≠ 0) ∧ ∀ i, MvPolynomial.eval x (f i) = 0) → p.eval (x l) = 0) → p = 0) :
    ((fun x : Fin r → ℂ ↦ x l) ''
      {x : Fin r → ℂ | (∀ j, x j ≠ 0) ∧ ∀ i, MvPolynomial.eval x (f i) = 0})ᶜ.Finite := by classical
  let V : Set (Fin r → ℂ) := {x | (∀ j, x j ≠ 0) ∧ ∀ i, MvPolynomial.eval x (f i) = 0}
  let φ : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ := Polynomial.aeval (MvPolynomial.X l)
  let : Algebra (Polynomial ℂ) (MvPolynomial (Fin r) ℂ) := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ (Polynomial ℂ) (MvPolynomial (Fin r) ℂ) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by simp [RingHom.algebraMap_toAlgebra, φ]
  have hfp : φ.toRingHom.FinitePresentation := RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_restrict_scalars_finitePresentation ℂ _ _)
  let g : MvPolynomial (Fin r) ℂ := ∏ j : Fin r, MvPolynomial.X j
  let W : Set (PrimeSpectrum (MvPolynomial (Fin r) ℂ)) :=
    PrimeSpectrum.zeroLocus (Set.range f) ∩ (PrimeSpectrum.basicOpen g : Set _)
  have hW_const : Topology.IsConstructible W := Topology.IsConstructible.inter
    (Topology.isConstructible_compl.mp ((PrimeSpectrum.isRetrocompact_zeroLocus_compl
      (Set.finite_range f)).isConstructible (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl))
    PrimeSpectrum.isConstructible_basicOpen
  let pt : ℂ → PrimeSpectrum (Polynomial ℂ) := fun z ↦
    ⟨Ideal.span {Polynomial.X - Polynomial.C z}, (Ideal.span_singleton_prime
      (Polynomial.X_sub_C_ne_zero z)).mpr (Polynomial.irreducible_X_sub_C z).prime⟩
  have hpt_pre : pt ⁻¹' (PrimeSpectrum.comap φ.toRingHom '' W) = (fun x ↦ x l) '' V := by
    ext z; simp only [Set.mem_preimage, Set.mem_image]; constructor
    · rintro ⟨P, ⟨hP_zero, hP_open⟩, hP_eq⟩
      obtain ⟨x, hx_loc, hxg⟩ : ∃ x ∈ MvPolynomial.zeroLocus ℂ P.asIdeal, eval x g ≠ 0 := by
        by_contra h_all; push Not at h_all; obtain ⟨k, hk⟩ : g ∈ P.asIdeal.radical := by
          rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) P.asIdeal, mem_vanishingIdeal_iff]
          simpa [coe_aeval_eq_eval] using h_all
        exact hP_open (P.isPrime.mem_of_pow_mem k hk)
      have hmem : Polynomial.X - Polynomial.C z ∈ (pt z).asIdeal :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [← hP_eq] at hmem; have hXl : MvPolynomial.X l - MvPolynomial.C z ∈ P.asIdeal := by
        simpa [φ] using hmem
      exact ⟨x, ⟨fun j hj ↦ hxg (by simp [g, Finset.prod_eq_zero (Finset.mem_univ j) hj]),
        fun i ↦ hx_loc _ (hP_zero ⟨i, rfl⟩)⟩, sub_eq_zero.mp (by simpa using hx_loc _ hXl)⟩
    · rintro ⟨x, ⟨hx_nz, hx_f⟩, rfl⟩; refine ⟨pointToPoint (k := ℂ) x,
        ⟨fun p ⟨i, hi⟩ ↦ by simpa [pointToPoint, ← hi] using hx_f i, by
          simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, pointToPoint,
            mem_vanishingIdeal_singleton_iff, map_prod, aeval_X, g]
          exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx_nz j⟩, ?_⟩
      ext p; simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, pointToPoint,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pt, Ideal.mem_span_singleton,
        Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, mem_vanishingIdeal_singleton_iff]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]; simp
  have hfin_or_cofin : ∀ S : Set (PrimeSpectrum (Polynomial ℂ)),
      Topology.IsConstructible S → (pt ⁻¹' S).Finite ∨ (pt ⁻¹' S)ᶜ.Finite := fun S hS ↦ by
    induction hS using Topology.IsConstructible.empty_union_induction with
    | open_retrocompact U hUopen hUcomp =>
        obtain ⟨G, hG_sub, hG_fin, hG_cov⟩ := (show IsCompact U by
          simpa using hUcomp isCompact_univ isOpen_univ).elim_finite_subcover_image
          (b := {g : Polynomial ℂ | (PrimeSpectrum.basicOpen g : Set _) ⊆ U})
          (fun g _ ↦ (PrimeSpectrum.basicOpen g).isOpen) fun P hP ↦
            let ⟨_, ⟨g, rfl⟩, hgP, hgU⟩ :=
              PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hUopen P hP
            Set.mem_biUnion hgU hgP
        rw [show U = ⋃ g ∈ hG_fin.toFinset, (PrimeSpectrum.basicOpen g : Set _) from
          Set.Subset.antisymm (fun P hP ↦ let ⟨g, hg, hgP⟩ := Set.mem_iUnion₂.mp (hG_cov hP)
            Set.mem_iUnion₂.mpr ⟨g, hG_fin.mem_toFinset.mpr hg, hgP⟩)
            (fun P hP ↦ let ⟨g, hgG, hgP⟩ := Set.mem_iUnion₂.mp hP
            hG_sub (hG_fin.mem_toFinset.mp hgG) hgP), Set.preimage_iUnion₂]
        induction hG_fin.toFinset using Finset.induction_on with
        | empty => left; simp
        | @insert g s _ ihs =>
            rw [Finset.set_biUnion_insert]; refine fin_or_compl_fin_union ?_ ihs
            rw [show pt ⁻¹' (PrimeSpectrum.basicOpen g : Set _) = {z : ℂ | g.eval z ≠ 0} by
              ext z; simp [pt, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot]]
            by_cases hg0 : g = 0
            exacts [Or.inl (by simp [hg0]), Or.inr <| by
              rw [show {z : ℂ | g.eval z ≠ 0}ᶜ = (g.roots.toFinset : Set ℂ) by
                ext z; simp [Polynomial.mem_roots hg0]]; exact Finset.finite_toSet _]
    | union _ _ _ _ ihs iht => rw [Set.preimage_union]; exact fin_or_compl_fin_union ihs iht
    | compl _ _ ihs => rw [Set.preimage_compl, compl_compl]; exact ihs.symm
  rcases hfin_or_cofin _ (PrimeSpectrum.isConstructible_comap_image hfp hW_const) with hfin | _
  · rw [hpt_pre] at hfin; exfalso
    exact (Finset.prod_ne_zero_iff.mpr fun z _ ↦ Polynomial.X_sub_C_ne_zero z)
      (hdom (∏ z ∈ hfin.toFinset, (Polynomial.X - Polynomial.C z)) fun x hx ↦ by
        simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Finset.prod_eq_zero_iff, hfin.mem_toFinset]; exact ⟨x l, ⟨x, hx, rfl⟩, sub_self _⟩)
  · rwa [← hpt_pre]

end SemialgebraicPuiseuxHelpers

section PuiseuxCurveSelection
open TauCeti MvPolynomial

private noncomputable def realSliceMkC (r : ℕ) (w : (Unit ⊕ (Fin r ⊕ Fin r)) → ℝ) : Fin r → ℂ :=
  fun j ↦ (w (.inr (.inl j)) : ℂ) + (w (.inr (.inr j)) : ℂ) * Complex.I

private noncomputable def realSliceSet {r : ℕ} {ι : Type*} (f : ι → MvPolynomial (Fin r) ℂ)
    (l : Fin r) (invFlag : Bool) : Set ((Unit ⊕ (Fin r ⊕ Fin r)) → ℝ) :=
  let XR : Unit ⊕ (Fin r ⊕ Fin r) → MvPolynomial (Unit ⊕ (Fin r ⊕ Fin r)) ℝ := X
  let pNorm : MvPolynomial (Unit ⊕ (Fin r ⊕ Fin r)) ℝ := if invFlag then
    XR (.inl ()) * XR (.inr (.inl l)) - 1 else XR (.inr (.inl l)) - XR (.inl ())
  {w | 0 < eval w (XR (.inl ()))} ∩
    (⋂ j : Fin r, {w | eval w (XR (.inr (.inl j)) ^ 2 + XR (.inr (.inr j)) ^ 2) ≠ 0}) ∩
    (⋂ i : ι, {w | eval (realSliceMkC r w) (f i) = 0}) ∩
    ({w | eval w (XR (.inr (.inr l))) = 0} ∩ {w | eval w pNorm = 0})

private lemma real_slice_isSemialgebraic_and_mem {r : ℕ} {ι : Type*} [Finite ι]
    (f : ι → MvPolynomial (Fin r) ℂ) (l : Fin r) (invFlag : Bool)
    (hslice : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x : Fin r → ℂ, (∀ j, x j ≠ 0) ∧
      (∀ i, eval x (f i) = 0) ∧ x l = if invFlag then ((t⁻¹ : ℝ) : ℂ) else (t : ℂ)) :
    IsSemialgebraic (realSliceSet f l invFlag) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y : (Fin r ⊕ Fin r) → ℝ,
      Sum.elim (fun _ ↦ t) y ∈ realSliceSet f l invFlag := by
  classical have : Fintype ι := Fintype.ofFinite ι; let IdxC := Fin r ⊕ Fin r
  let XR : Unit ⊕ IdxC → MvPolynomial (Unit ⊕ IdxC) ℝ := X
  let pNorm : MvPolynomial (Unit ⊕ IdxC) ℝ := if invFlag then
    XR (.inl ()) * XR (.inr (.inl l)) - 1 else XR (.inr (.inl l)) - XR (.inl ())
  refine ⟨(((isSemialgebraic_eval_pos _).inter (IsSemialgebraic.iInter fun _ ↦
      isSemialgebraic_eval_ne_zero _)).inter (IsSemialgebraic.iInter fun i ↦ ?_)).inter
        ((isSemialgebraic_eval_eq_zero _).inter (isSemialgebraic_eval_eq_zero _)), ?_⟩
  · let L : Fin r → MvPolynomial (Unit ⊕ IdxC) ℂ := fun j ↦
      X (.inr (.inl j)) + X (.inr (.inr j)) * C Complex.I
    rw [show {w : (Unit ⊕ IdxC) → ℝ | eval (realSliceMkC r w) (f i) = 0} =
        {w | eval (fun s ↦ (w s : ℂ)) (bind₁ L (f i)) = 0} from by
      ext w
      change aeval (realSliceMkC r w) (f i) = 0 ↔ aeval (fun s ↦ (w s : ℂ)) (bind₁ L (f i)) = 0
      rw [aeval_bind₁, show (fun j ↦ aeval (fun s ↦ (w s : ℂ)) (L j)) = realSliceMkC r w from
        funext fun j ↦ by simp [L, realSliceMkC]]]
    exact isSemialgebraic_setOf_eval_ofReal_eq_zero _
  · filter_upwards [hslice, self_mem_nhdsWithin] with t ⟨x, hx_nz, hx_f, hx_l⟩ ht0
    refine ⟨Sum.elim (fun j ↦ (x j).re) (fun j ↦ (x j).im), ?_⟩
    have hmk : realSliceMkC r (Sum.elim (fun _ ↦ t)
        (Sum.elim (fun j ↦ (x j).re) (fun j ↦ (x j).im))) = x := by
      ext j; simp [realSliceMkC, Complex.re_add_im]
    refine ⟨⟨⟨by simpa [XR] using ht0, Set.mem_iInter.mpr fun j h0 ↦ hx_nz j ?_⟩,
      Set.mem_iInter.mpr fun i ↦ by simpa [hmk] using hx_f i⟩,
      by simp only [Set.mem_ofPred_eq, eval_X, Sum.elim_inr, hx_l]; cases invFlag <;> simp,
      by dsimp [pNorm, XR]; cases invFlag <;> simp [hx_l, ht0.ne']⟩
    have h0' : (x j).re ^ 2 + (x j).im ^ 2 = 0 := by simpa [XR] using h0
    exact Complex.ext (by simp; nlinarith [sq_nonneg (x j).re, sq_nonneg (x j).im])
      (by simp; nlinarith [sq_nonneg (x j).re, sq_nonneg (x j).im])

private lemma puiseux_complex_pair_normalize {k : ℕ} {yre yim : ℝ → ℝ}
    (hre : Real.IsPuiseuxWith k yre) (him : Real.IsPuiseuxWith k yim)
    (hnz : ∀ᶠ ε : ℝ in 𝓝[>] 0, yre (ε ^ k) ^ 2 + yim (ε ^ k) ^ 2 ≠ 0) :
    ∃ (αj : ℤ) (ure uim : ℝ → ℝ), AnalyticAt ℝ ure 0 ∧ AnalyticAt ℝ uim 0 ∧
      (ure 0 ^ 2 + uim 0 ^ 2 ≠ 0) ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
        yre (ε ^ k) = ε ^ αj * ure ε ∧ yim (ε ^ k) = ε ^ αj * uim ε := by
  have hpow := tendsto_pow_nhdsGT_pos hre.1
  rcases Real.exists_normalized_of_isPuiseuxWith hre with hre0 | ⟨m1, h1, hh1, hh1_0, hev1⟩ <;>
  rcases Real.exists_normalized_of_isPuiseuxWith him with him0 | ⟨m2, h2, hh2, hh2_0, hev2⟩
  · obtain ⟨ε, hε⟩ := (hnz.and ((hpow.eventually hre0).and (hpow.eventually him0))).exists
    exfalso; simp [hε.2.1, hε.2.2] at hε
  · exact ⟨m2, fun _ ↦ 0, h2, analyticAt_const, hh2, by simp [hh2_0],
      (hpow.eventually hre0).and hev2 |>.mono fun _ ⟨h1, h2⟩ ↦ ⟨by simp [h1], h2⟩⟩
  · exact ⟨m1, h1, fun _ ↦ 0, hh1, analyticAt_const, by simp [hh1_0],
      hev1.and (hpow.eventually him0) |>.mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, by simp [h2]⟩⟩
  · let αj := min m1 m2; let d1 := (m1 - αj).toNat; let d2 := (m2 - αj).toNat
    have hd1 : (d1 : ℤ) = m1 - αj := Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_left _ _))
    have hd2 : (d2 : ℤ) = m2 - αj := Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_right _ _))
    refine ⟨αj, fun ε ↦ ε ^ d1 * h1 ε, fun ε ↦ ε ^ d2 * h2 ε,
      (analyticAt_id.pow d1).mul hh1, (analyticAt_id.pow d2).mul hh2, ?_, ?_⟩
    · rcases le_total m1 m2 with hm | hm
      · simpa [show d1 = 0 by omega] using
          ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hh1_0) (sq_nonneg _))
      · simpa [show d2 = 0 by omega] using
          ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hh2_0))
    · filter_upwards [hev1, hev2, self_mem_nhdsWithin] with ε hε1 hε2 hε0
      exact ⟨by rw [hε1, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hε0.ne', hd1, add_sub_cancel],
        by rw [hε2, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hε0.ne', hd2, add_sub_cancel]⟩

private lemma eval_puiseux_eq_zero_of_real_slice {r : ℕ} {f : MvPolynomial (Fin r) ℂ}
    {α : Fin r → ℤ} {r_min : ℝ} (hr_min_pos : 0 < r_min) {u : Fin r → ℂ → ℂ}
    (hu_an : ∀ j, AnalyticOnNhd ℂ (u j) (Metric.ball 0 r_min))
    (hev_t : ∀ᶠ t : ℝ in 𝓝[>] 0, eval (fun j ↦ (t : ℂ) ^ (α j) * u j t) f = 0)
    {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) r_min \ {0}) :
    eval (fun j ↦ ε ^ (α j) * u j ε) f = 0 := by
  let K : ℕ := ∑ j : Fin r, f.degreeOf j * (-α j).toNat
  let G : ℂ → ℂ := fun z ↦ ∑ d ∈ f.support, f.coeff d *
    z ^ (K + ∑ j : Fin r, (d j : ℤ) * α j).toNat * ∏ j : Fin r, u j z ^ d j
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 r_min) := fun z hz ↦
    Finset.analyticAt_fun_sum _ fun d _ ↦ (analyticAt_const.mul (analyticAt_id.pow _)).mul
      (Finset.analyticAt_fun_prod _ fun j _ ↦ (hu_an j z hz).pow _)
  have hG_eq : ∀ z ∈ Metric.ball (0 : ℂ) r_min \ {0},
      G z = z ^ K * eval (fun j ↦ z ^ (α j) * u j z) f := fun z hz ↦ by
    rw [eval_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hK_ge : 0 ≤ (K : ℤ) + ∑ j : Fin r, (d j : ℤ) * α j := by
      have hsum_le : ∑ j : Fin r, (d j : ℤ) * (-α j) ≤ K := by
        rw [show (K : ℤ) = ∑ j : Fin r, (f.degreeOf j : ℤ) * ((-α j).toNat : ℤ) by simp [K]]
        exact Finset.sum_le_sum fun j _ ↦
          (mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (Int.natCast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (degreeOf_eq_sup j f ▸
              Finset.le_sup (f := fun m : Fin r →₀ ℕ ↦ m j) hd)) (Int.natCast_nonneg _))
      linarith [show ∑ j : Fin r, (d j : ℤ) * (-α j) = -∑ j : Fin r, (d j : ℤ) * α j by
        simp [mul_neg, Finset.sum_neg_distrib]]
    have hzprod : ∀ s : Finset (Fin r),
        (∏ j ∈ s, z ^ ((d j : ℤ) * α j)) = z ^ ∑ j ∈ s, (d j : ℤ) * α j := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ hz.2, ih]
    rw [show z ^ (K + ∑ j : Fin r, (d j : ℤ) * α j).toNat =
        z ^ (K : ℤ) * z ^ ∑ j : Fin r, (d j : ℤ) * α j by
      rw [← zpow_natCast, Int.toNat_of_nonneg hK_ge, zpow_add₀ hz.2], ← hzprod Finset.univ,
      show (∏ j ∈ d.support, (z ^ α j * u j z) ^ d j) =
        (∏ j : Fin r, z ^ ((d j : ℤ) * α j)) * ∏ j : Fin r, u j z ^ d j by
      rw [Finset.prod_subset (Finset.subset_univ d.support)
        (fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj]), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm (α j), mul_comm]]
    simp only [zpow_natCast]; ring
  have hG0 := vanish_ball_of_eventually_nhdsGT hr_min_pos hG_an (by
    filter_upwards [hev_t, self_mem_nhdsWithin,
      eventually_nhdsGT_pos_iff.mpr ⟨r_min, hr_min_pos, fun _ _ htr ↦ htr⟩] with t ht_eval ht0 htr
    rw [hG_eq _ ⟨by simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_of_pos ht0]
      using htr, Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht0).ne'⟩, ht_eval, mul_zero]) hε.1
  rw [hG_eq ε hε] at hG0; exact (mul_eq_zero.mp hG0).resolve_left (pow_ne_zero K hε.2)

private lemma exists_puiseux_curve_of_real_slice {r : ℕ} {ι : Type*} [Finite ι]
    (f : ι → MvPolynomial (Fin r) ℂ) (l : Fin r) (invFlag : Bool)
    (hslice : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x : Fin r → ℂ, (∀ j, x j ≠ 0) ∧
      (∀ i, eval x (f i) = 0) ∧ x l = if invFlag then ((t⁻¹ : ℝ) : ℂ) else (t : ℂ)) :
    ∃ (k : ℕ) (α : Fin r → ℤ) (a : Fin r → ℂ) (R : ℝ) (u : Fin r → ℂ → ℂ),
      1 ≤ k ∧ α ≠ 0 ∧ (∀ j, a j ≠ 0) ∧ 0 < R ∧ (∀ j, AnalyticOnNhd ℂ (u j) (Metric.ball 0 R)) ∧
      (∀ j, u j 0 = a j) ∧ α l = (if invFlag then -(k : ℤ) else (k : ℤ)) ∧ u l = (fun _ ↦ 1) ∧
      ∀ ε ∈ Metric.ball (0 : ℂ) R \ {0},
        (∀ j, ε ^ (α j) * u j ε ≠ 0) ∧ ∀ i, eval (fun j ↦ ε ^ (α j) * u j ε) (f i) = 0 := by
  classical have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hS, hex⟩ := real_slice_isSemialgebraic_and_mem f l invFlag hslice
  obtain ⟨y, hy_pui, hy_ev⟩ := exists_puiseux_pi_of_semialgebraic hS hex
  obtain ⟨k, hk_pos, m₀, h₀, hh₀, hev₀⟩ := Real.exists_common_ramification y hy_pui
  have hy_with : ∀ j, Real.IsPuiseuxWith k (y j) := fun j ↦ ⟨hk_pos, m₀ j, h₀ j, hh₀ j, hev₀ j⟩
  have hpow := tendsto_pow_nhdsGT_pos hk_pos
  choose α_raw ure uim hure_an huim_an h0_nz hev_pair using fun j : Fin r ↦
    puiseux_complex_pair_normalize (hy_with (.inl j)) (hy_with (.inr j))
      ((hpow.eventually hy_ev).mono fun ε hε ↦ by simpa using Set.mem_iInter.mp hε.1.1.2 j)
  let α : Fin r → ℤ := fun j ↦ if j = l then (if invFlag then -(k : ℤ) else (k : ℤ)) else α_raw j
  obtain ⟨rC, hrC_pos, U, hU_an, hU_real⟩ :=
    exists_complexification_pi (u := Sum.elim ure uim) (Sum.rec hure_an huim_an)
  let u : Fin r → ℂ → ℂ := fun j ε ↦ if j = l then 1 else U (.inl j) ε + Complex.I * U (.inr j) ε
  let a : Fin r → ℂ := fun j ↦ u j 0; have ha_nz : ∀ j, a j ≠ 0 := fun j ↦ by
    by_cases hj : j = l
    · simp [a, u, hj]
    · intro h0; have hz : ((ure j 0 : ℂ) + Complex.I * (uim j 0 : ℂ)) = 0 := by
        simpa [a, u, hj, ← Complex.ofReal_zero, hU_real (.inl j) 0 (by simpa),
          hU_real (.inr j) 0 (by simpa)] using h0
      exact h0_nz j (by simp [show ure j 0 = 0 by simpa using congrArg Complex.re hz,
        show uim j 0 = 0 by simpa using congrArg Complex.im hz])
  have hu_an : ∀ j, AnalyticOnNhd ℂ (u j) (Metric.ball 0 rC) := fun j ε hε ↦ by
    by_cases hj : j = l
    exacts [by simpa [u, hj] using analyticAt_const, by
      simp only [u, hj, ↓reduceIte]
      exact (hU_an (.inl j) ε hε).add (analyticAt_const.mul (hU_an (.inr j) ε hε))]
  obtain ⟨δ_nz, hδ_nz_pos, hmem_nz⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_all.mpr
    fun j ↦ (hu_an j 0 (Metric.mem_ball_self hrC_pos)).continuousAt.eventually_ne (ha_nz j))
  obtain ⟨δ_ev, hδ_ev_pos, hδ_ev⟩ := eventually_nhdsGT_pos_iff.mp
    ((hpow.eventually hy_ev).and (Filter.eventually_all.mpr hev_pair))
  let r_min : ℝ := min rC (min δ_ev δ_nz)
  have hr_min_pos : 0 < r_min := lt_min hrC_pos (lt_min hδ_ev_pos hδ_nz_pos)
  have hu_an_min : ∀ j, AnalyticOnNhd ℂ (u j) (Metric.ball 0 r_min) := fun j ↦
    (hu_an j).mono (Metric.ball_subset_ball (min_le_left _ _))
  refine ⟨k, α, a, r_min, u, hk_pos, fun hα0 ↦ by
      have hl0 := congr_fun hα0 l; simp only [α, ↓reduceIte] at hl0
      cases invFlag <;> simp at hl0 <;> omega,
    ha_nz, hr_min_pos, hu_an_min, fun _ ↦ rfl, by simp [α], funext fun _ ↦ by simp [u],
    fun ε hε ↦ ⟨fun j ↦ mul_ne_zero (zpow_ne_zero _ hε.2) (hmem_nz
      ((Metric.mem_ball.mp hε.1).trans_le ((min_le_right _ _).trans (min_le_right _ _))) j),
      fun i ↦ eval_puiseux_eq_zero_of_real_slice hr_min_pos hu_an_min (by
        refine eventually_nhdsGT_pos_iff.mpr ⟨min rC δ_ev, lt_min hrC_pos hδ_ev_pos, ?_⟩
        intro t ht0 htr; obtain ⟨hS_t, hp_t⟩ := hδ_ev ht0 (htr.trans_le (min_le_right _ _))
        have hx_eq : (fun j ↦ (t : ℂ) ^ (α j) * u j t) =
            realSliceMkC r (Sum.elim (fun _ ↦ t ^ k) (fun m ↦ y m (t ^ k))) := by
          ext j; by_cases hj : j = l
          · obtain ⟨hIm0, hReEq⟩ := hS_t.2
            simp only [Set.mem_ofPred_eq, eval_X, Sum.elim_inr] at hIm0
            have hre_val : y (.inl l) (t ^ k) = if invFlag then (t ^ k)⁻¹ else t ^ k := by
              cases invFlag <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
                map_sub, map_mul, map_one, eval_X, Sum.elim_inr, Sum.elim_inl] at hReEq ⊢
              exacts [sub_eq_zero.mp hReEq, eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hReEq)]
            simp [u, hj, realSliceMkC, hIm0, hre_val, show ((t : ℂ) ^ (α l)) =
              ((if invFlag then (t ^ k)⁻¹ else t ^ k : ℝ) : ℂ) by cases invFlag <;> simp [α]]
          · obtain ⟨hre_t, him_t⟩ := hp_t j
            have hlt : |t| < rC := by simpa [abs_of_pos ht0] using htr.trans_le (min_le_left _ _)
            simp only [u, hj, ↓reduceIte, realSliceMkC, Sum.elim_inr, Sum.elim_inl, α,
              hU_real (.inl j) t hlt, hU_real (.inr j) t hlt, hre_t, him_t]; push_cast; ring
        rw [hx_eq, Set.mem_iInter.mp hS_t.1.2 i]) hε⟩⟩

/-- Puiseux curve selection (dominant coordinate): if `V = {x ∈ (ℂ \ {0})^r | ∀ i, f_i(x) = 0}`
projects dominantly onto coordinate `l`, there exist convergent complex Puiseux solutions in
`Metric.ball 0 R \ {0}` with `x_l(ε) = ε^k` and `x_l(ε) = ε^(-k)` (`k ≥ 1`). -/
theorem exists_puiseux_curve_of_dominant_coord {r : ℕ} {ι : Type*} [Finite ι]
    (f : ι → MvPolynomial (Fin r) ℂ) (l : Fin r) (hdom : ∀ p : Polynomial ℂ,
      (∀ x : Fin r → ℂ, ((∀ j, x j ≠ 0) ∧ ∀ i, eval x (f i) = 0) → p.eval (x l) = 0) → p = 0) :
    (∃ (k : ℕ) (α : Fin r → ℤ) (a : Fin r → ℂ) (R : ℝ) (u : Fin r → ℂ → ℂ),
      1 ≤ k ∧ α ≠ 0 ∧ (∀ j, a j ≠ 0) ∧ 0 < R ∧ (∀ j, AnalyticOnNhd ℂ (u j) (Metric.ball 0 R)) ∧
      (∀ j, u j 0 = a j) ∧ α l = (k : ℤ) ∧ u l = (fun _ ↦ 1) ∧ ∀ ε ∈ Metric.ball (0 : ℂ) R \ {0},
        (∀ j, ε ^ (α j) * u j ε ≠ 0) ∧ ∀ i, eval (fun j ↦ ε ^ (α j) * u j ε) (f i) = 0) ∧
    (∃ (k : ℕ) (α : Fin r → ℤ) (a : Fin r → ℂ) (R : ℝ) (u : Fin r → ℂ → ℂ),
      1 ≤ k ∧ α ≠ 0 ∧ (∀ j, a j ≠ 0) ∧ 0 < R ∧ (∀ j, AnalyticOnNhd ℂ (u j) (Metric.ball 0 R)) ∧
      (∀ j, u j 0 = a j) ∧ α l = -(k : ℤ) ∧ u l = (fun _ ↦ 1) ∧ ∀ ε ∈ Metric.ball (0 : ℂ) R \ {0},
        (∀ j, ε ^ (α j) * u j ε ≠ 0) ∧ ∀ i, eval (fun j ↦ ε ^ (α j) * u j ε) (f i) = 0) := by
  have hcofin := proj_cofinite_of_dominant f l hdom
  have havoid : ∀ {S : Set ℝ}, S.Finite → ∀ᶠ t : ℝ in 𝓝[>] 0, t ∉ S := fun {S} hS ↦ by classical
    rw [eventually_nhdsGT_pos_iff]; by_cases hne : (hS.toFinset.filter (0 < ·)).Nonempty
    exacts [⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun t hpos hlt ht ↦
      hlt.not_ge (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr ht, hpos⟩))⟩,
      ⟨1, one_pos, fun t hpos _ ht ↦
        hne ⟨t, Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr ht, hpos⟩⟩⟩]
  have hmk : ∀ invFlag : Bool, ∀ {g : ℝ → ℂ}, Function.Injective g →
      (∀ t, g t = if invFlag then ((t⁻¹ : ℝ) : ℂ) else (t : ℂ)) →
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x : Fin r → ℂ, (∀ j, x j ≠ 0) ∧
        (∀ i, eval x (f i) = 0) ∧ x l = if invFlag then ((t⁻¹ : ℝ) : ℂ) else (t : ℂ) :=
    fun invFlag g hg hgeq ↦ (havoid (hcofin.preimage hg.injOn)).mono fun t ht ↦ by
      obtain ⟨x, hx, hxl⟩ := show g t ∈ (fun x : Fin r → ℂ ↦ x l) ''
        {x | (∀ j, x j ≠ 0) ∧ ∀ i, eval x (f i) = 0} from by_contra ht
      exact ⟨x, hx.1, hx.2, hxl.trans (hgeq t)⟩
  refine ⟨?_, ?_⟩
  · simpa using exists_puiseux_curve_of_real_slice f l false
      (hmk false Complex.ofReal_injective fun _ ↦ rfl)
  · simpa using exists_puiseux_curve_of_real_slice f l true
      (hmk true (fun _ _ h ↦ inv_injective (Complex.ofReal_injective h)) fun _ ↦ rfl)

/-- Puiseux curve selection (infinite torus variety): if `V = {x ∈ (ℂ \ {0})^r | ∀ i, f_i(x) = 0}`
is infinite, there exists a convergent complex Puiseux solution `x_j(ε) = ε^{α_j} u_j(ε)` in
`Metric.ball 0 R \ {0}` with `α ≠ 0` and `u_j(0) ≠ 0`. -/
theorem exists_puiseux_curve_of_infinite_torus {r : ℕ} {ι : Type*} [Finite ι]
    (f : ι → MvPolynomial (Fin r) ℂ)
    (hinf : {x : Fin r → ℂ | (∀ j, x j ≠ 0) ∧ ∀ i, eval x (f i) = 0}.Infinite) :
    ∃ (k : ℕ) (α : Fin r → ℤ) (a : Fin r → ℂ) (R : ℝ) (u : Fin r → ℂ → ℂ),
      1 ≤ k ∧ α ≠ 0 ∧ (∀ j, a j ≠ 0) ∧ 0 < R ∧ (∀ j, AnalyticOnNhd ℂ (u j) (Metric.ball 0 R)) ∧
      (∀ j, u j 0 = a j) ∧ ∀ ε ∈ Metric.ball (0 : ℂ) R \ {0},
        (∀ j, ε ^ (α j) * u j ε ≠ 0) ∧ ∀ i, eval (fun j ↦ ε ^ (α j) * u j ε) (f i) = 0 := by
  obtain ⟨l, hl_inf⟩ : ∃ l : Fin r, ((fun x : Fin r → ℂ ↦ x l) ''
      {x : Fin r → ℂ | (∀ j, x j ≠ 0) ∧ ∀ i, eval x (f i) = 0}).Infinite := by
    by_contra hfin; push Not at hfin
    exact hinf ((Set.Finite.pi' hfin).subset fun x hx l ↦ ⟨x, hx, rfl⟩)
  obtain ⟨⟨k, α, a, R, u, hk, hα, ha, hR, hu, hu0, _, _, heval⟩, _⟩ :=
    exists_puiseux_curve_of_dominant_coord f l fun p hp ↦ by_contra fun hp0 ↦
      hl_inf ((Finset.finite_toSet p.roots.toFinset).subset fun z ⟨x, hx, hxl⟩ ↦ by
        simpa [Polynomial.mem_roots hp0, ← hxl] using hp x hx)
  exact ⟨k, α, a, R, u, hk, hα, ha, hR, hu, hu0, heval⟩

end PuiseuxCurveSelection

namespace Dynamics

/-- Concrete witness for complex Puiseux curve selection: the hyperbola `x₀ * x₁ - 1 = 0` in
`(ℂ \ {0})^2` admits convergent complex Puiseux series parametrizations with `x₀(ε) = ε^k`. -/
theorem exists_puiseux_hyperbola_witness :
    let f : Fin 1 → MvPolynomial (Fin 2) ℂ := fun _ ↦ MvPolynomial.X 0 * MvPolynomial.X 1 - 1
    (∃ (k : ℕ) (α : Fin 2 → ℤ) (a : Fin 2 → ℂ) (R : ℝ) (u : Fin 2 → ℂ → ℂ),
      1 ≤ k ∧ α ≠ 0 ∧ (∀ j, a j ≠ 0) ∧ 0 < R ∧ (∀ j, AnalyticOnNhd ℂ (u j) (Metric.ball 0 R)) ∧
      (∀ j, u j 0 = a j) ∧ α 0 = (k : ℤ) ∧ u 0 = (fun _ ↦ 1) ∧ ∀ ε ∈ Metric.ball (0 : ℂ) R \ {0},
        (∀ j, ε ^ (α j) * u j ε ≠ 0) ∧
        ∀ i, MvPolynomial.eval (fun j ↦ ε ^ (α j) * u j ε) (f i) = 0) := by
  intro f; refine (exists_puiseux_curve_of_dominant_coord f 0 fun p hp ↦ ?_).1
  by_contra hp0; exact (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ)))
    ((Finset.finite_toSet p.roots.toFinset).subset fun z hz ↦ by
      have hz0 : z ≠ 0 := by simpa using hz
      simpa [Polynomial.mem_roots hp0] using hp ![z, z⁻¹]
        ⟨Fin.forall_fin_two.mpr ⟨hz0, inv_ne_zero hz0⟩, fun _ ↦ by simp [f, mul_inv_cancel₀ hz0]⟩)

end Dynamics

end Papers.«arxiv_2308_12901»
