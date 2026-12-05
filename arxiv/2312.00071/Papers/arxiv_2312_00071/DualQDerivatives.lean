module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00071.BinaryHeatBridge

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exact `q`-Derivatives of `wBinSeq`, `phiBin`, and `barPsiRd`

Under standard Lean axioms, this module proves the exact `q`-derivative identities of Stojnic
(*Studying Hopfield models via fully lifted random duality theory*, `arXiv:2312.00071v1`,
`eq:prac16`, `eq:negthmprac1eq1`, `eq:ovlpeq1`):

- `hasDerivAt_phiBin_q`: exact interior `q_{j+2}`-derivative of `phiBin`;
- `barPsiRdQDeriv`: closed-form overlap difference
  `((c j.castSucc.succ - c j.succ.succ) / 2) * (ovlpPFormula d q c j - p j.castSucc.succ)`;
- `hasDerivAt_barPsiRd_q` and `hasDerivWithinAt_barPsiRd_q`: interior and one-sided interval
  `q`-derivatives of `barPsiRd α d p q c γSq s`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

private lemma exp_mul_wBinSeq_eq_rpow {d : ℕ} (q c : Fin (d + 2) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin d, 0 < c k.castSucc.succ) (c_num h : ℝ) :
    Real.exp (c_num * wBinSeq d q c h) =
      (zetaBinSeq d q c h) ^ (c_num / c (Fin.last d).castSucc) := by
  have hzp := (zetaBinSeq_pos_cont_bound d q c hc0 hc_in).2.1 h
  have hc_ne : c (Fin.last d).castSucc ≠ 0 := by
    cases d with
    | zero => simpa using hc0.ne'
    | succ d' => exact (hc_in (Fin.last d')).ne'
  rw [wBinSeq_def, Real.rpow_def_of_pos hzp]
  congr 1; field_simp [hc_ne]

lemma hasDerivAt_wBinSeq_q_aux :
    ∀ (k : ℕ) (q c : Fin (k + 4) → ℝ) (_ : Antitone q) (_ : 0 < c 0)
      (_ : ∀ m : Fin (k + 2), 0 < c m.castSucc.succ) (j : Fin (k + 1)) {t₀ : ℝ},
      t₀ ∈ Ioo (q j.succ.succ.castSucc) (q j.castSucc.castSucc.castSucc) →
      ∀ x : ℝ, HasDerivAt
        (fun t ↦ wBinSeq (k + 2) (Function.update q j.castSucc.succ.castSucc t) c x)
        (((c j.succ.succ.castSucc - c j.castSucc.succ.castSucc) / 2) *
          ovlpPKernel (Function.update q j.castSucc.succ.castSucc t₀) c j.castSucc x) t₀
  | k, q, c, hq_anti, hc0, hc_in, j, t₀, ht₀, x => by
      refine Fin.lastCases (motive := fun j : Fin (k + 1) ↦
          t₀ ∈ Ioo (q j.succ.succ.castSucc) (q j.castSucc.castSucc.castSucc) →
          HasDerivAt (fun t ↦ wBinSeq (k + 2) (Function.update q j.castSucc.succ.castSucc t) c x)
            (((c j.succ.succ.castSucc - c j.castSucc.succ.castSucc) / 2) *
              ovlpPKernel (Function.update q j.castSucc.succ.castSucc t₀) c j.castSucc x) t₀)
        ?_ (fun i : Fin k ↦ ?_) j ht₀
      · intro ht₀_last
        let j_last : Fin (k + 1) := Fin.last k
        let idx_l : Fin (k + 4) := j_last.castSucc.succ.castSucc
        let q' : Fin (k + 3) → ℝ := fun m ↦ q m.castSucc
        let c' : Fin (k + 3) → ℝ := fun m ↦ c m.castSucc
        let q'' : Fin (k + 2) → ℝ := fun m ↦ q m.castSucc.castSucc
        let c'' : Fin (k + 2) → ℝ := fun m ↦ c m.castSucc.castSucc
        let f : ℝ → ℝ := wBinSeq k q'' c''
        let f' : ℝ → ℝ := fun y ↦ phiOpBin k q'' c'' y barXOpt
        have hf_cont : Continuous f := wBinSeq_continuous hc0 (fun m ↦ hc_in m.castSucc.castSucc)
        have hf_lip : ∀ a b, |f a - f b| ≤ |a - b| :=
          abs_wBinSeq_sub_le hc0 (fun m ↦ hc_in m.castSucc.castSucc)
        obtain ⟨hf'_m, hf'_bd_raw⟩ := phiOpBin_meas_bounds k q'' c'' hc0
          (fun m ↦ hc_in m.castSucc.castSucc) measurable_barXOpt
          (fun y ↦ abs_le.mp (abs_barXOpt_le_one y))
        have hf'_bd : ∀ y, |f' y| ≤ 1 := fun y ↦ abs_le.mpr (hf'_bd_raw y)
        have hf_deriv : ∀ y ≠ 0, HasDerivAt f (f' y) y :=
          fun _ hy ↦ hasDerivAt_wBinSeq_h k q'' c'' hc0 (fun m ↦ hc_in m.castSucc.castSucc) hy
        let c₁ : ℝ := c j_last.castSucc.succ.castSucc
        let c₂ : ℝ := c j_last.succ.succ.castSucc
        have hc₁ : 0 < c₁ := hc_in (Fin.last k).castSucc
        have hc₂ : 0 < c₂ := hc_in (Fin.last k).succ
        have hstep := hasDerivAt_gaussConvW_two_step_q hf_cont hf_lip hf'_m hf'_bd hf_deriv
          hc₁ hc₂ ht₀_last.1 ht₀_last.2 x
        dsimp only at hstep
        have hc_in_l : ∀ m : Fin (k + 1), 0 < c' m.castSucc.succ := fun m ↦ hc_in m.castSucc
        have hw_eq (t : ℝ) (ht : t ∈ Ioo (q j_last.succ.succ.castSucc)
            (q j_last.castSucc.castSucc.castSucc)) :
            wBinSeq (k + 2) (Function.update q idx_l t) c x =
              c₂⁻¹ * Real.log (∫ z : ℝ, Real.exp (c₂ * gaussConvW f c₁
                (q j_last.castSucc.castSucc.castSucc - t)
                (x + √(t - q j_last.succ.succ.castSucc) * z)) ∂(gaussianReal 0 1)) := by
          let qt := Function.update q idx_l t
          let qt' : Fin (k + 3) → ℝ := fun m ↦ qt m.castSucc
          have hv₁ : 0 < q j_last.castSucc.castSucc.castSucc - t := sub_pos.mpr ht.2
          have ha₂ : sflCk qt (Fin.last (k + 1)).castSucc =
              √(t - q j_last.succ.succ.castSucc) := by
            rw [show sflCk qt (Fin.last (k + 1)).castSucc =
                √(qt (Fin.last (k + 1)).castSucc.castSucc - qt (Fin.last (k + 1)).castSucc.succ)
                from ProbabilityTheory.sflRdtC_def qt _]
            have h1 : (Fin.last (k + 1) : Fin (k + 2)).castSucc.castSucc = idx_l := by
              ext; simp [idx_l, j_last]
            have h2 : (Fin.last (k + 1) : Fin (k + 2)).castSucc.succ =
                j_last.succ.succ.castSucc := by ext; simp [j_last]
            have hne : j_last.succ.succ.castSucc ≠ idx_l :=
              Fin.ext_iff.ne.mpr (by dsimp only [idx_l, j_last]; simp)
            dsimp only [qt]
            rw [h1, h2, Function.update_of_ne hne, Function.update_self]
          have hW₁_eq (y : ℝ) : wBinSeq (k + 1) qt' c' y =
              gaussConvW f c₁ (q j_last.castSucc.castSucc.castSucc - t) y := by
            have hqt'' (m : Fin (k + 1)) : qt' m.castSucc.castSucc = q'' m.castSucc := by
              dsimp only [qt', qt, q'']
              rw [Function.update_of_ne (Fin.ext_iff.ne.mpr (by
                have := m.isLt; dsimp only [idx_l, j_last]; simp; omega))]
            have ha₁ : sflCk qt' (Fin.last k).castSucc =
                √(q j_last.castSucc.castSucc.castSucc - t) := by
              rw [show sflCk qt' (Fin.last k).castSucc =
                  √(qt' (Fin.last k).castSucc.castSucc - qt' (Fin.last k).castSucc.succ)
                  from ProbabilityTheory.sflRdtC_def qt' _]
              have h1 : ((Fin.last k : Fin (k + 1)).castSucc.castSucc).castSucc =
                  j_last.castSucc.castSucc.castSucc := by ext; simp [j_last]
              have h2 : ((Fin.last k : Fin (k + 1)).castSucc.succ).castSucc = idx_l := by
                ext; simp [idx_l, j_last]
              have hne : j_last.castSucc.castSucc.castSucc ≠ idx_l :=
                Fin.ext_iff.ne.mpr (by dsimp only [idx_l, j_last]; simp)
              dsimp only [qt', qt]; rw [h1, h2, Function.update_of_ne hne, Function.update_self]
            have hha₁_pos : 0 < sflCk qt' (Fin.last k).castSucc := by
              rw [ha₁, Real.sqrt_pos]; exact hv₁
            have hgW := gaussConvW_eq_wBinSeq_succ qt' c' hc0 hc_in_l y hha₁_pos
            rw [ha₁, Real.sq_sqrt hv₁.le] at hgW
            rw [show wBinSeq k (fun m ↦ qt' m.castSucc) (fun m ↦ c' m.castSucc) = f from by
                ext y'; exact wBinSeq_congr_params hqt'' (fun _ ↦ rfl) y',
              show c' (Fin.last k).succ.castSucc = c₁ from
                congrArg c (Fin.ext (by dsimp only [j_last]; simp))] at hgW
            exact hgW.symm
          rw [wBinSeq_succ (k + 1) qt c hc0 hc_in x, parisiLogMoment_def]
          have hc_eq : c (Fin.last (k + 1)).succ.castSucc = c₂ :=
            congrArg c (Fin.ext (by dsimp only [j_last]; simp))
          rw [ha₂, hc_eq, show (fun m : Fin (k + 3) ↦ qt m.castSucc) = qt' from rfl,
            show (fun m : Fin (k + 3) ↦ c m.castSucc) = c' from rfl]
          simp_rw [hW₁_eq]
        have hev : (fun t ↦ wBinSeq (k + 2) (Function.update q idx_l t) c x) =ᶠ[𝓝 t₀]
            fun t ↦ c₂⁻¹ * Real.log (∫ z : ℝ, Real.exp (c₂ * gaussConvW f c₁
              (q j_last.castSucc.castSucc.castSucc - t)
              (x + √(t - q j_last.succ.succ.castSucc) * z)) ∂(gaussianReal 0 1)) := by
          filter_upwards [Ioo_mem_nhds ht₀_last.1 ht₀_last.2] with t ht
          exact hw_eq t ht
        refine (hstep.congr_of_eventuallyEq hev).congr_deriv ?_
        have hv₁₀ : 0 < q j_last.castSucc.castSucc.castSucc - t₀ := sub_pos.mpr ht₀_last.2
        let qt₀' : Fin (k + 3) → ℝ := fun m ↦ Function.update q idx_l t₀ m.castSucc
        have ha₁₀ : sflCk qt₀' (Fin.last k).castSucc =
            √(q j_last.castSucc.castSucc.castSucc - t₀) := by
          rw [show sflCk qt₀' (Fin.last k).castSucc =
              √(qt₀' (Fin.last k).castSucc.castSucc - qt₀' (Fin.last k).castSucc.succ)
              from ProbabilityTheory.sflRdtC_def qt₀' _]
          dsimp only [qt₀']
          rw [show ((Fin.last k : Fin (k + 1)).castSucc.castSucc).castSucc =
                j_last.castSucc.castSucc.castSucc from by ext; simp [j_last],
            show ((Fin.last k : Fin (k + 1)).castSucc.succ).castSucc = idx_l from by
              ext; simp [idx_l, j_last],
            Function.update_of_ne (Fin.ext_iff.ne.mpr (by dsimp only [idx_l, j_last]; simp)),
            Function.update_self]
        have ha₂₀ : sflCk (Function.update q idx_l t₀) (Fin.last (k + 1)).castSucc =
            √(t₀ - q j_last.succ.succ.castSucc) := by
          rw [show sflCk (Function.update q idx_l t₀) (Fin.last (k + 1)).castSucc =
              √(Function.update q idx_l t₀ (Fin.last (k + 1)).castSucc.castSucc -
                Function.update q idx_l t₀ (Fin.last (k + 1)).castSucc.succ)
              from ProbabilityTheory.sflRdtC_def _ _]
          rw [show (Fin.last (k + 1) : Fin (k + 2)).castSucc.castSucc = idx_l from by
              ext; simp [idx_l, j_last],
            show (Fin.last (k + 1) : Fin (k + 2)).castSucc.succ =
              j_last.succ.succ.castSucc from by ext; simp [j_last],
            Function.update_self,
            Function.update_of_ne (Fin.ext_iff.ne.mpr (by dsimp only [idx_l, j_last]; simp))]
        have hqt₀'' (m : Fin (k + 1)) : qt₀' m.castSucc.castSucc = q'' m.castSucc := by
          dsimp only [qt₀', q'']
          rw [Function.update_of_ne (Fin.ext_iff.ne.mpr (by
            have := m.isLt; dsimp only [idx_l, j_last]; simp; omega))]
        have hha₁₀_pos : 0 < sflCk qt₀' (Fin.last k).castSucc := by
          rw [ha₁₀, Real.sqrt_pos]; exact hv₁₀
        have hWx_match (y : ℝ) :
            gaussConvWx f c₁ (q j_last.castSucc.castSucc.castSucc - t₀) y =
              phiOpBin (k + 1) qt₀' c' y barXOpt := by
          have hZc := gaussConvZ_eq_zetaBinSeq_succ qt₀' c' hc0 hc_in_l y hha₁₀_pos
          rw [show wBinSeq k (fun m ↦ qt₀' m.castSucc) (fun m ↦ c' m.castSucc) = f from by
              ext y'; exact wBinSeq_congr_params hqt₀'' (fun _ ↦ rfl) y',
            show c' (Fin.last k).succ.castSucc = c₁ from
              congrArg c (Fin.ext (by dsimp only [j_last]; simp))] at hZc
          rw [← Real.sq_sqrt hv₁₀.le, ← ha₁₀,
            gaussConvWx_eq_integral_gaussianReal hf_cont hf_lip hf'_m hf'_bd hf_deriv hc₁
              (sq_pos_of_pos hha₁₀_pos) y, Real.sqrt_sq hha₁₀_pos.le, hZc, phiOpBin_succ]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          have hz_eq : zetaBinSeq k (fun m ↦ qt₀' m.castSucc) (fun m ↦ c' m.castSucc) =
              zetaBinSeq k q'' c'' := by
            ext y'
            exact zetaBinSeq_congr_params k hqt₀'' (fun _ ↦ rfl) y'
          have hf'_eq : phiOpBin k (fun m ↦ qt₀' m.castSucc) (fun m ↦ c' m.castSucc) =
              phiOpBin k q'' c'' := by
            ext y' F'
            exact phiOpBin_congr_params k hqt₀'' (fun _ ↦ rfl) y' F'
          rw [hz_eq, hf'_eq]
          dsimp only [f]
          rw [exp_mul_wBinSeq_eq_rpow q'' c'' hc0 (fun m ↦ hc_in m.castSucc.castSucc) c₁ _]
          rfl
        have hW₁_match (y : ℝ) :
            gaussConvW f c₁ (q j_last.castSucc.castSucc.castSucc - t₀) y =
              wBinSeq (k + 1) qt₀' c' y := by
          have hgW := gaussConvW_eq_wBinSeq_succ qt₀' c' hc0 hc_in_l y hha₁₀_pos
          rw [ha₁₀, Real.sq_sqrt hv₁₀.le] at hgW
          rw [show wBinSeq k (fun m ↦ qt₀' m.castSucc) (fun m ↦ c' m.castSucc) = f from by
              ext y'; exact wBinSeq_congr_params hqt₀'' (fun _ ↦ rfl) y',
            show c' (Fin.last k).succ.castSucc = c₁ from
              congrArg c (Fin.ext (by dsimp only [j_last]; simp))] at hgW
          exact hgW
        have hZ_match :
            (∫ z : ℝ, Real.exp (c₂ * gaussConvW f c₁ (q j_last.castSucc.castSucc.castSucc - t₀)
              (x + √(t₀ - q j_last.succ.succ.castSucc) * z)) ∂(gaussianReal 0 1)) =
              zetaBinSeq (k + 2) (Function.update q idx_l t₀) c x := by
          rw [zetaBinSeq_succ]; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [ha₂₀, hW₁_match,
            show c₂ = c (Fin.last (k + 1)).succ.castSucc from
              congrArg c (Fin.ext (by dsimp only [j_last]; simp)),
            exp_mul_wBinSeq_eq_rpow qt₀' c' hc0 hc_in_l _ _]
        rw [ovlpPKernel_castSucc_eq_level, phiOpBinLevel_def, hZ_match]
        congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [ha₂₀, hW₁_match, hWx_match, ovlpPKernel_last,
          show c₂ = c (Fin.last (k + 1)).succ.castSucc from
            congrArg c (Fin.ext (by dsimp only [j_last]; simp)),
          exp_mul_wBinSeq_eq_rpow qt₀' c' hc0 hc_in_l _ _]
      · intro ht₀_i
        cases k with
        | zero => exact i.elim0
        | succ k' =>
          let q' : Fin (k' + 4) → ℝ := fun m ↦ q m.castSucc
          let c' : Fin (k' + 4) → ℝ := fun m ↦ c m.castSucc
          have hq'_anti : Antitone q' := fun _ _ hij ↦
            hq_anti (Fin.castSucc_le_castSucc_iff.mpr hij)
          have hc'_in : ∀ m : Fin (k' + 2), 0 < c' m.castSucc.succ := fun m ↦ hc_in m.castSucc
          let idx_i : Fin (k' + 5) := i.castSucc.castSucc.succ.castSucc
          let idx'_i : Fin (k' + 4) := i.castSucc.succ.castSucc
          have hupd (t : ℝ) :
              (fun m : Fin (k' + 4) ↦ Function.update q idx_i t m.castSucc) =
                Function.update q' idx'_i t := by
            ext m; by_cases hm : m = idx'_i
            · subst hm; have h1 : idx'_i.castSucc = idx_i := by ext; simp [idx'_i, idx_i]
              rw [Function.update_self, h1, Function.update_self]
            · rw [Function.update_of_ne hm, Function.update_of_ne (by
                intro h0; apply hm; ext; have := congrArg Fin.val h0
                simpa [idx_i, idx'_i] using this)]
          have ha_const (t : ℝ) : sflCk (Function.update q idx_i t) (Fin.last (k' + 2)).castSucc =
              sflCk q (Fin.last (k' + 2)).castSucc := by
            rw [show sflCk (Function.update q idx_i t) (Fin.last (k' + 2)).castSucc =
                √(Function.update q idx_i t (Fin.last (k' + 2)).castSucc.castSucc -
                  Function.update q idx_i t (Fin.last (k' + 2)).castSucc.succ)
                from ProbabilityTheory.sflRdtC_def _ _,
              show sflCk q (Fin.last (k' + 2)).castSucc =
                √(q (Fin.last (k' + 2)).castSucc.castSucc - q (Fin.last (k' + 2)).castSucc.succ)
                from ProbabilityTheory.sflRdtC_def q _]
            rw [Function.update_of_ne (Fin.ext_iff.ne.mpr (by
                dsimp only [idx_i]; simp; omega)),
              Function.update_of_ne (Fin.ext_iff.ne.mpr (by
                dsimp only [idx_i]; simp; omega))]
          let s : Set ℝ := Ioo (q i.castSucc.succ.succ.castSucc)
            (q i.castSucc.castSucc.castSucc.castSucc)
          have hs : s ∈ 𝓝 t₀ := Ioo_mem_nhds ht₀_i.1 ht₀_i.2
          let U : ℝ → ℝ → ℝ := fun t y ↦ wBinSeq (k' + 2) (Function.update q' idx'_i t) c' y
          let c_diff : ℝ := (c' i.succ.succ.castSucc - c' i.castSucc.succ.castSucc) / 2
          let U' : ℝ → ℝ → ℝ := fun t y ↦
            c_diff * ovlpPKernel (Function.update q' idx'_i t) c' i.castSucc y
          have hU_deriv (y : ℝ) (t : ℝ) (ht : t ∈ s) :
              HasDerivAt (fun u ↦ U u y) (U' t y) t :=
            hasDerivAt_wBinSeq_q_aux k' q' c' hq'_anti hc0 hc'_in i ht y
          have hU_cont (t : ℝ) (_ : t ∈ s) : Continuous (U t) :=
            wBinSeq_continuous hc0 hc'_in
          have hU_lip (t : ℝ) (_ : t ∈ s) (a b : ℝ) : |U t a - U t b| ≤ |a - b| :=
            abs_wBinSeq_sub_le (d := k' + 2) hc0 hc'_in a b
          have hU_bd : ∀ t ∈ s, |U t 0| ≤
              (k' + 2 : ℝ) * parisiLogMoment (gaussianReal 0 1)
                (Finset.univ.sup' Finset.univ_nonempty fun m : Fin (k' + 2) ↦ c' m.castSucc.succ)
                (fun z ↦ √(max (q' 0 - q' (Fin.last (k' + 3))) 0) * |z|) := by
            intro t ht
            let C_hi :=
              Finset.univ.sup' Finset.univ_nonempty fun m : Fin (k' + 2) ↦ c' m.castSucc.succ
            let A_hi := √(max (q' 0 - q' (Fin.last (k' + 3))) 0)
            have hC_pos : 0 < C_hi := lt_of_lt_of_le (hc'_in 0)
              (Finset.le_sup' (fun m : Fin (k' + 2) ↦ c' m.castSucc.succ) (Finset.mem_univ 0))
            have hqt'_anti : Antitone (Function.update q' idx'_i t) := by
              intro a b hab
              by_cases ha : a = idx'_i <;> by_cases hb : b = idx'_i
              · subst ha hb; exact le_rfl
              · subst ha; rw [Function.update_self, Function.update_of_ne hb]
                have hlt : idx'_i < b := lt_of_le_of_ne hab (Ne.symm hb)
                have hle : i.succ.succ.castSucc ≤ b := Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
                exact (hq'_anti hle).trans ht.1.le
              · subst hb; rw [Function.update_of_ne ha, Function.update_self]
                have hlt : a < idx'_i := lt_of_le_of_ne hab ha
                have hle : a ≤ i.castSucc.castSucc.castSucc := Fin.le_castSucc_iff.mpr hlt
                exact ht.2.le.trans (hq'_anti hle)
              · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hq'_anti hab
            have h0_eq_q : Function.update q' idx'_i t 0 = q' 0 := by
              rw [Function.update_of_ne (Fin.ext_iff.ne.mpr (by dsimp only [idx'_i]; simp))]
            have hl_eq_q :
                Function.update q' idx'_i t (Fin.last (k' + 3)) = q' (Fin.last (k' + 3)) := by
              rw [Function.update_of_ne (Fin.ext_iff.ne.mpr (by
                dsimp only [idx'_i]; simp; omega))]
            have ha_le (m : Fin (k' + 2)) :
                |sflCk (Function.update q' idx'_i t) m.castSucc| ≤ A_hi := by
              rw [show sflCk (Function.update q' idx'_i t) m.castSucc =
                  √(Function.update q' idx'_i t m.castSucc.castSucc -
                    Function.update q' idx'_i t m.castSucc.succ)
                  from ProbabilityTheory.sflRdtC_def _ _,
                abs_of_nonneg (Real.sqrt_nonneg _)]
              refine Real.sqrt_le_sqrt (le_trans (sub_le_sub (hqt'_anti (Fin.zero_le _))
                (hqt'_anti (Fin.le_last _))) ?_)
              rw [h0_eq_q, hl_eq_q]; exact le_max_left _ _
            have hnn := wBinSeq_nonneg (q := Function.update q' idx'_i t) hc0 hc'_in 0
            have hle := wBinSeq_le_add_abs (k' + 2) (Function.update q' idx'_i t) c' hc0 hc'_in
              hC_pos (A_hi := A_hi) (Real.sqrt_nonneg _)
              (fun m ↦ Finset.le_sup' (fun m' : Fin (k' + 2) ↦ c' m'.castSucc.succ)
                (Finset.mem_univ m))
              ha_le 0
            rw [abs_zero, add_zero] at hle
            rw [abs_of_nonneg hnn]
            simpa only [Nat.cast_add, Nat.cast_ofNat] using hle
          have hU'_meas (t : ℝ) (_ : t ∈ s) : Measurable (U' t) :=
            measurable_const.mul (ovlpPKernel_meas_bounds (k' + 2) (Function.update q' idx'_i t)
              c' hc0 hc'_in i.castSucc).1
          have hU'_bd (t : ℝ) (_ : t ∈ s) (y : ℝ) : |U' t y| ≤ |c_diff| := by
            have hbd := (ovlpPKernel_meas_bounds (k' + 2) (Function.update q' idx'_i t)
              c' hc0 hc'_in i.castSucc).2 y
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [hbd.1], hbd.2⟩)
          have hp := (hasDerivAt_parisiLogMoment_uniform_t
            (c_out := c (Fin.last (k' + 2)).succ.castSucc)
            (a := sflCk q (Fin.last (k' + 2)).castSucc) (h := x) hs
            (by simpa only [Fin.succ_castSucc] using hc_in (Fin.last (k' + 2)))
            (abs_nonneg c_diff) hU_cont
            (fun t ht y ↦ (hU_lip t ht y 0).trans_eq (by rw [sub_zero]))
            hU_bd hU'_meas hU'_bd hU_deriv).1
          have hfn_eq : (fun t ↦ parisiLogMoment (gaussianReal 0 1)
              (c (Fin.last (k' + 2)).succ.castSucc)
              (fun z ↦ U t (x + sflCk q (Fin.last (k' + 2)).castSucc * z))) =
              fun t ↦ wBinSeq (k' + 3) (Function.update q idx_i t) c x := by
            ext t
            rw [wBinSeq_succ (k' + 2) (Function.update q idx_i t) c hc0 hc_in x, ha_const t]
            congr 1; ext z; dsimp only [U]; rw [hupd t]
          rw [hfn_eq] at hp
          refine hp.congr_deriv ?_
          rw [ovlpPKernel_castSucc_eq_level, phiOpBinLevel_def, hupd t₀]
          change (∫ z : ℝ, Real.exp (c (Fin.last (k' + 2)).succ.castSucc *
              U t₀ (x + sflCk q (Fin.last (k' + 2)).castSucc * z)) ∂(gaussianReal 0 1))⁻¹ *
            ∫ z : ℝ, Real.exp (c (Fin.last (k' + 2)).succ.castSucc *
              U t₀ (x + sflCk q (Fin.last (k' + 2)).castSucc * z)) *
              U' t₀ (x + sflCk q (Fin.last (k' + 2)).castSucc * z) ∂(gaussianReal 0 1) =
            c_diff * ∫ z : ℝ, ((zetaBinSeq (k' + 2) (Function.update q' idx'_i t₀) c'
                (x + sflCk (Function.update q idx_i t₀) (Fin.last (k' + 2)).castSucc * z)) ^
                (c (Fin.last (k' + 2)).succ.castSucc / c (Fin.last (k' + 2)).castSucc.castSucc) /
                zetaBinSeq (k' + 3) (Function.update q idx_i t₀) c x) *
              ovlpPKernel (Function.update q' idx'_i t₀) c' i.castSucc
                (x + sflCk (Function.update q idx_i t₀) (Fin.last (k' + 2)).castSucc * z)
              ∂(gaussianReal 0 1)
          have hZ_eq : (∫ z : ℝ, Real.exp (c (Fin.last (k' + 2)).succ.castSucc *
              U t₀ (x + sflCk q (Fin.last (k' + 2)).castSucc * z)) ∂(gaussianReal 0 1)) =
              zetaBinSeq (k' + 3) (Function.update q idx_i t₀) c x := by
            rw [zetaBinSeq_succ, ha_const t₀]
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only [U]
            rw [hupd t₀, exp_mul_wBinSeq_eq_rpow (Function.update q' idx'_i t₀) c' hc0 hc'_in _ _]
          rw [hZ_eq, ha_const t₀]
          have hpull : (∫ z : ℝ, Real.exp (c (Fin.last (k' + 2)).succ.castSucc *
              U t₀ (x + sflCk q (Fin.last (k' + 2)).castSucc * z)) *
              U' t₀ (x + sflCk q (Fin.last (k' + 2)).castSucc * z) ∂(gaussianReal 0 1)) =
              c_diff * ∫ z : ℝ, Real.exp (c (Fin.last (k' + 2)).succ.castSucc *
                U t₀ (x + sflCk q (Fin.last (k' + 2)).castSucc * z)) *
                ovlpPKernel (Function.update q' idx'_i t₀) c' i.castSucc
                  (x + sflCk q (Fin.last (k' + 2)).castSucc * z) ∂(gaussianReal 0 1) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only [U']; ring
          rw [hpull]
          have hrew : (∫ z : ℝ, Real.exp (c (Fin.last (k' + 2)).succ.castSucc *
              U t₀ (x + sflCk q (Fin.last (k' + 2)).castSucc * z)) *
              ovlpPKernel (Function.update q' idx'_i t₀) c' i.castSucc
                (x + sflCk q (Fin.last (k' + 2)).castSucc * z) ∂(gaussianReal 0 1)) /
              zetaBinSeq (k' + 3) (Function.update q idx_i t₀) c x =
              ∫ z : ℝ, ((zetaBinSeq (k' + 2) (Function.update q' idx'_i t₀) c'
                  (x + sflCk q (Fin.last (k' + 2)).castSucc * z)) ^
                  ((c (Fin.last (k' + 2)).castSucc.castSucc)⁻¹ *
                    c (Fin.last (k' + 2)).succ.castSucc) /
                  zetaBinSeq (k' + 3) (Function.update q idx_i t₀) c x) *
                ovlpPKernel (Function.update q' idx'_i t₀) c' i.castSucc
                  (x + sflCk q (Fin.last (k' + 2)).castSucc * z) ∂(gaussianReal 0 1) := by
            rw [← integral_div]
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only [U]
            rw [exp_mul_wBinSeq_eq_rpow (Function.update q' idx'_i t₀) c' hc0 hc'_in _ _]
            change ((zetaBinSeq (k' + 2) (Function.update q' idx'_i t₀) c'
                (x + sflCk q (Fin.last (k' + 2)).castSucc * z)) ^
                (c (Fin.last (k' + 2)).succ.castSucc / c (Fin.last (k' + 2)).castSucc.castSucc) *
                ovlpPKernel (Function.update q' idx'_i t₀) c' i.castSucc
                  (x + sflCk q (Fin.last (k' + 2)).castSucc * z)) /
                zetaBinSeq (k' + 3) (Function.update q idx_i t₀) c x = _
            rw [div_eq_inv_mul (c (Fin.last (k' + 2)).succ.castSucc)]
            ring
          rw [mul_left_comm, inv_mul_eq_div, hrew]
          simp_rw [← div_eq_inv_mul]

/-- Exact interior `q`-derivative of `phiBin d q c`. -/
theorem hasDerivAt_phiBin_q {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (j : Fin d) {t₀ : ℝ}
    (hlo : q j.succ.succ < t₀) (hhi : t₀ < q j.castSucc.castSucc) :
    HasDerivAt (fun t ↦ phiBin d (Function.update q j.castSucc.succ t) c)
      (((c j.succ.succ - c j.castSucc.succ) / 2) *
        ovlpPFormula d (Function.update q j.castSucc.succ t₀) c j) t₀ := by
  cases d with
  | zero => exact j.elim0
  | succ k =>
    have hc0 : 0 < c 0 := by rw [h.2.2.2.2.2.2.1]; exact zero_lt_one
    refine Fin.lastCases (motive := fun j : Fin (k + 1) ↦
        q j.succ.succ < t₀ → t₀ < q j.castSucc.castSucc →
        HasDerivAt (fun t ↦ phiBin (k + 1) (Function.update q j.castSucc.succ t) c)
          (((c j.succ.succ - c j.castSucc.succ) / 2) *
            ovlpPFormula (k + 1) (Function.update q j.castSucc.succ t₀) c j) t₀)
      ?_ (fun i : Fin k ↦ ?_) j hlo hhi
    · intro ht₀_lo ht₀_hi
      let j_l : Fin (k + 1) := Fin.last k
      let idx : Fin (k + 3) := j_l.castSucc.succ
      let q' : Fin (k + 2) → ℝ := fun m ↦ q m.castSucc
      let c' : Fin (k + 2) → ℝ := fun m ↦ c m.castSucc
      let f : ℝ → ℝ := wBinSeq k q' c'
      let f' : ℝ → ℝ := fun y ↦ phiOpBin k q' c' y barXOpt
      have hf_cont : Continuous f := wBinSeq_continuous hc0 (fun m ↦ h.c_inner_pos m.castSucc)
      have hf_lip : ∀ a b, |f a - f b| ≤ |a - b| :=
        abs_wBinSeq_sub_le hc0 (fun m ↦ h.c_inner_pos m.castSucc)
      obtain ⟨hf'_m, hf'_bd_raw⟩ := phiOpBin_meas_bounds k q' c' hc0
        (fun m ↦ h.c_inner_pos m.castSucc) measurable_barXOpt
        (fun y ↦ abs_le.mp (abs_barXOpt_le_one y))
      have hf'_bd : ∀ y, |f' y| ≤ 1 := fun y ↦ abs_le.mpr (hf'_bd_raw y)
      have hf_deriv : ∀ y ≠ 0, HasDerivAt f (f' y) y :=
        fun _ hy ↦ hasDerivAt_wBinSeq_h k q' c' hc0 (fun m ↦ h.c_inner_pos m.castSucc) hy
      let c₁ : ℝ := c j_l.castSucc.succ
      have hc₁ : 0 < c₁ := h.c_inner_pos j_l
      have hstep := hasDerivAt_phiBin_last_step_q hf_cont hf_lip hf'_m hf'_bd hf_deriv
        hc₁ ht₀_lo ht₀_hi
      have hfn_eq : (fun t ↦ phiBin (k + 1) (Function.update q idx t) c) =ᶠ[𝓝 t₀]
          fun t ↦ ∫ z : ℝ, gaussConvW f c₁ (q j_l.castSucc.castSucc - t)
            (√(t - q j_l.succ.succ) * z) ∂(gaussianReal 0 1) := by
        filter_upwards [Ioo_mem_nhds ht₀_lo ht₀_hi] with t ht
        let qt := Function.update q idx t
        have hv₁ : 0 < q j_l.castSucc.castSucc - t := sub_pos.mpr ht.2
        have ha_out : sflCk qt (Fin.last (k + 1)) = √(t - q j_l.succ.succ) := by
          rw [show sflCk qt (Fin.last (k + 1)) =
              √(qt (Fin.last (k + 1)).castSucc - qt (Fin.last (k + 1)).succ)
              from ProbabilityTheory.sflRdtC_def qt _]
          dsimp only [qt]
          rw [show (Fin.last (k + 1) : Fin (k + 2)).castSucc = idx from by ext; simp [idx, j_l],
            show (Fin.last (k + 1) : Fin (k + 2)).succ = j_l.succ.succ from by ext; simp [j_l],
            Function.update_self,
            Function.update_of_ne (Fin.ext_iff.ne.mpr (by dsimp only [idx, j_l]; simp))]
        have ha_in : sflCk qt (Fin.last k).castSucc = √(q j_l.castSucc.castSucc - t) := by
          rw [show sflCk qt (Fin.last k).castSucc =
              √(qt (Fin.last k).castSucc.castSucc - qt (Fin.last k).castSucc.succ)
              from ProbabilityTheory.sflRdtC_def qt _]
          dsimp only [qt]
          rw [show (Fin.last k : Fin (k + 1)).castSucc.castSucc = j_l.castSucc.castSucc from by
              ext; simp [j_l],
            show (Fin.last k : Fin (k + 1)).castSucc.succ = idx from by ext; simp [idx, j_l],
            Function.update_of_ne (Fin.ext_iff.ne.mpr (by dsimp only [idx, j_l]; simp)),
            Function.update_self]
        have hqt' : (fun m : Fin (k + 2) ↦ qt m.castSucc) =
            Function.update q' (Fin.last (k + 1)) t := by
          ext m; dsimp only [qt, q']; by_cases hm : m = Fin.last (k + 1)
          · subst hm
            rw [Function.update_self, show (Fin.last (k + 1)).castSucc = idx from by
              ext; simp [idx, j_l], Function.update_self]
          · rw [Function.update_of_ne hm, Function.update_of_ne (Fin.ext_iff.ne.mpr (by
              have := Fin.val_lt_last hm; dsimp only [idx, j_l]; simp; omega))]
        have hha_pos : 0 < sflCk qt (Fin.last k).castSucc := by
          rw [ha_in, Real.sqrt_pos]; exact hv₁
        rw [phiBin_eq_integral_wBinSeq qt c hc0 h.c_inner_pos, ha_out]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        have hgW := gaussConvW_eq_wBinSeq_succ qt c hc0 h.c_inner_pos
          (√(t - q j_l.succ.succ) * z) hha_pos
        rw [ha_in, Real.sq_sqrt hv₁.le] at hgW
        have hfc : wBinSeq k (fun m ↦ qt m.castSucc) (fun m ↦ c m.castSucc) = f := by
          ext y; refine wBinSeq_congr_params (fun m ↦ ?_) (fun _ ↦ rfl) y
          rw [congrFun hqt' m.castSucc, Function.update_of_ne (Fin.castSucc_lt_last m).ne]
        rw [hfc] at hgW; exact hgW.symm
      refine (hstep.congr_of_eventuallyEq hfn_eq).congr_deriv ?_
      have hc_last : c j_l.succ.succ = 0 := by
        rw [show j_l.succ.succ = Fin.last (k + 2) from by ext; simp [j_l], h.2.2.2.2.2.2.2.1]
      rw [hc_last, zero_sub, neg_div, ovlpPFormula_def]
      congr 1
      let qt₀ := Function.update q idx t₀
      have hv₁₀ : 0 < q j_l.castSucc.castSucc - t₀ := sub_pos.mpr ht₀_hi
      have ha_out₀ : sflCk qt₀ (Fin.last (k + 1)) = √(t₀ - q j_l.succ.succ) := by
        rw [show sflCk qt₀ (Fin.last (k + 1)) =
            √(qt₀ (Fin.last (k + 1)).castSucc - qt₀ (Fin.last (k + 1)).succ)
            from ProbabilityTheory.sflRdtC_def qt₀ _]
        dsimp only [qt₀]
        rw [show (Fin.last (k + 1) : Fin (k + 2)).castSucc = idx from by ext; simp [idx, j_l],
          show (Fin.last (k + 1) : Fin (k + 2)).succ = j_l.succ.succ from by ext; simp [j_l],
          Function.update_self,
          Function.update_of_ne (Fin.ext_iff.ne.mpr (by dsimp only [idx, j_l]; simp))]
      have ha_in₀ : sflCk qt₀ (Fin.last k).castSucc = √(q j_l.castSucc.castSucc - t₀) := by
        rw [show sflCk qt₀ (Fin.last k).castSucc =
            √(qt₀ (Fin.last k).castSucc.castSucc - qt₀ (Fin.last k).castSucc.succ)
            from ProbabilityTheory.sflRdtC_def qt₀ _]
        dsimp only [qt₀]
        rw [show (Fin.last k : Fin (k + 1)).castSucc.castSucc = j_l.castSucc.castSucc from by
            ext; simp [j_l],
          show (Fin.last k : Fin (k + 1)).castSucc.succ = idx from by ext; simp [idx, j_l],
          Function.update_of_ne (Fin.ext_iff.ne.mpr (by dsimp only [idx, j_l]; simp)),
          Function.update_self]
      have hqt₀' : (fun m : Fin (k + 2) ↦ qt₀ m.castSucc) =
          Function.update q' (Fin.last (k + 1)) t₀ := by
        ext m; dsimp only [qt₀, q']; by_cases hm : m = Fin.last (k + 1)
        · subst hm; rw [Function.update_self,
            show (Fin.last (k + 1)).castSucc = idx from by ext; simp [idx, j_l],
            Function.update_self]
        · rw [Function.update_of_ne hm, Function.update_of_ne (Fin.ext_iff.ne.mpr (by
            have := Fin.val_lt_last hm; dsimp only [idx, j_l]; simp; omega))]
      have hha₀_pos : 0 < sflCk qt₀ (Fin.last k).castSucc := by
        rw [ha_in₀, Real.sqrt_pos]; exact hv₁₀
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      change gaussConvWx f c₁ (q j_l.castSucc.castSucc - t₀) (√(t₀ - q j_l.succ.succ) * z) ^ 2 =
        ovlpPKernel qt₀ c (Fin.last k) (sflCk qt₀ (Fin.last (k + 1)) * z)
      have hZc := gaussConvZ_eq_zetaBinSeq_succ qt₀ c hc0 h.c_inner_pos
        (√(t₀ - q j_l.succ.succ) * z) hha₀_pos
      rw [show wBinSeq k (fun m ↦ qt₀ m.castSucc) (fun m ↦ c m.castSucc) = f from by
          ext y; refine wBinSeq_congr_params (fun m ↦ ?_) (fun _ ↦ rfl) y
          rw [congrFun hqt₀' m.castSucc, Function.update_of_ne (Fin.castSucc_lt_last m).ne],
        show c (Fin.last k).succ.castSucc = c₁ from rfl] at hZc
      rw [ovlpPKernel_last, ha_out₀, ← Real.sq_sqrt hv₁₀.le, ← ha_in₀,
        gaussConvWx_eq_integral_gaussianReal hf_cont hf_lip hf'_m hf'_bd hf_deriv hc₁
          (sq_pos_of_pos hha₀_pos) (√(t₀ - q j_l.succ.succ) * z),
        Real.sqrt_sq hha₀_pos.le, hZc, phiOpBin_succ]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      have hz_eq : zetaBinSeq k (fun m ↦ qt₀ m.castSucc) (fun m ↦ c m.castSucc) =
          zetaBinSeq k q' c' := by
        ext y; refine zetaBinSeq_congr_params k (fun m ↦ ?_) (fun _ ↦ rfl) y
        rw [congrFun hqt₀' m.castSucc, Function.update_of_ne (Fin.castSucc_lt_last m).ne]
      have hf'_eq : phiOpBin k (fun m ↦ qt₀ m.castSucc) (fun m ↦ c m.castSucc) =
          phiOpBin k q' c' := by
        ext y F'; refine phiOpBin_congr_params k (fun m ↦ ?_) (fun _ ↦ rfl) y F'
        rw [congrFun hqt₀' m.castSucc, Function.update_of_ne (Fin.castSucc_lt_last m).ne]
      rw [hz_eq, hf'_eq]
      dsimp only [f]
      rw [exp_mul_wBinSeq_eq_rpow q' c' hc0 (fun m ↦ h.c_inner_pos m.castSucc) c₁ _]
      rfl
    · intro ht₀_lo ht₀_hi
      cases k with
      | zero => exact i.elim0
      | succ k' =>
        let idx_i : Fin (k' + 4) := i.castSucc.castSucc.succ
        let c_diff : ℝ := (c i.castSucc.succ.succ - c i.castSucc.castSucc.succ) / 2
        let s : Set ℝ := Ioo (q i.castSucc.succ.succ) (q i.castSucc.castSucc.castSucc)
        have hs : s ∈ 𝓝 t₀ := Ioo_mem_nhds ht₀_lo ht₀_hi
        have ha_const (t : ℝ) : sflCk (Function.update q idx_i t) (Fin.last (k' + 2)) =
            sflCk q (Fin.last (k' + 2)) := by
          rw [show sflCk (Function.update q idx_i t) (Fin.last (k' + 2)) =
              √(Function.update q idx_i t (Fin.last (k' + 2)).castSucc -
                Function.update q idx_i t (Fin.last (k' + 2)).succ)
              from ProbabilityTheory.sflRdtC_def _ _,
            show sflCk q (Fin.last (k' + 2)) =
              √(q (Fin.last (k' + 2)).castSucc - q (Fin.last (k' + 2)).succ)
              from ProbabilityTheory.sflRdtC_def q _]
          rw [Function.update_of_ne (Fin.ext_iff.ne.mpr (by dsimp only [idx_i]; simp; omega)),
            Function.update_of_ne (Fin.ext_iff.ne.mpr (by dsimp only [idx_i]; simp; omega))]
        let a_out : ℝ := sflCk q (Fin.last (k' + 2))
        let F : ℝ → ℝ → ℝ := fun t z ↦ wBinSeq (k' + 2) (Function.update q idx_i t) c (a_out * z)
        let F' : ℝ → ℝ → ℝ := fun t z ↦
          c_diff * ovlpPKernel (Function.update q idx_i t) c i.castSucc (a_out * z)
        have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) (gaussianReal 0 1) :=
          ((wBinSeq_continuous hc0 h.c_inner_pos).comp
            (continuous_const.mul continuous_id)).aestronglyMeasurable
        have hF_int0 : Integrable (F t₀) (gaussianReal 0 1) := by
          refine (integrable_mul_abs_gaussianReal
            |wBinSeq (k' + 2) (Function.update q idx_i t₀) c 0| |a_out|).mono'
            (hF_meas t₀) (ae_of_all _ fun z ↦ ?_)
          rw [Real.norm_eq_abs]
          have h1 := abs_wBinSeq_sub_le (q := Function.update q idx_i t₀) (c := c) hc0 h.c_inner_pos
            (a_out * z) 0
          rw [sub_zero, abs_mul] at h1
          have htri := abs_add_le (wBinSeq (k' + 2) (Function.update q idx_i t₀) c 0)
            (wBinSeq (k' + 2) (Function.update q idx_i t₀) c (a_out * z) -
              wBinSeq (k' + 2) (Function.update q idx_i t₀) c 0)
          rw [add_sub_cancel] at htri
          linarith
        have hF'_meas : AEStronglyMeasurable (F' t₀) (gaussianReal 0 1) :=
          (measurable_const.mul ((ovlpPKernel_meas_bounds (k' + 2) (Function.update q idx_i t₀)
            c hc0 h.c_inner_pos i.castSucc).1.comp (by fun_prop))).aestronglyMeasurable
        have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
          (μ := gaussianReal 0 1) hs (F := F) (F' := F') (bound := fun _ ↦ |c_diff|)
          (Eventually.of_forall hF_meas) hF_int0 hF'_meas ?_ (integrable_const _) ?_).2
        · have hfn_eq : (fun t ↦ phiBin (k' + 2) (Function.update q idx_i t) c) =
              fun t ↦ ∫ z : ℝ, F t z ∂(gaussianReal 0 1) := by
            ext t; rw [phiBin_eq_integral_wBinSeq _ c hc0 h.c_inner_pos]; dsimp only [F, a_out]
            rw [ha_const t]
          rw [hfn_eq]
          refine hderiv.congr_deriv ?_
          dsimp only [F', a_out]; rw [ovlpPFormula_def, ha_const t₀, integral_const_mul]
        · refine ae_of_all _ fun z t _ ↦ ?_
          have hbd := (ovlpPKernel_meas_bounds (k' + 2) (Function.update q idx_i t) c hc0
            h.c_inner_pos i.castSucc).2 (a_out * z)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [hbd.1], hbd.2⟩)
        · refine ae_of_all _ fun z t ht ↦ ?_
          have hi_idx : idx_i = i.castSucc.succ.castSucc := by ext; simp [idx_i]
          have hlo' : q i.succ.succ.castSucc < t := ht.1
          have hhi' : t < q i.castSucc.castSucc.castSucc := ht.2
          have hd := hasDerivAt_wBinSeq_q_aux k' q c h.2.2.2.2.2.1 hc0 h.c_inner_pos i ⟨hlo', hhi'⟩
            (a_out * z)
          dsimp only [F', F]
          rw [hi_idx]
          refine hd.congr_deriv ?_
          dsimp only [c_diff]; simp only [Fin.succ_castSucc]

/-- Exact derivative value of `barPsiRd α d p q c γSq s` with respect to inner overlap coordinate
`q (j.castSucc.succ)` (`eq:prac16`, `eq:negthmprac1eq1`, `eq:ovlpeq1`):
`((c (j.castSucc.succ) - c (j.succ.succ)) / 2) * (ovlpPFormula d q c j - p (j.castSucc.succ))`. -/
@[expose] def barPsiRdQDeriv {d : ℕ} (p q c : Fin (d + 2) → ℝ) (j : Fin d) : ℝ :=
  ((c j.castSucc.succ - c j.succ.succ) / 2) * (ovlpPFormula d q c j - p j.castSucc.succ)

lemma barPsiRdQDeriv_def {d : ℕ} (p q c : Fin (d + 2) → ℝ) (j : Fin d) :
    barPsiRdQDeriv p q c j =
      ((c j.castSucc.succ - c j.succ.succ) / 2) * (ovlpPFormula d q c j - p j.castSucc.succ) := rfl

private lemma hasDerivAt_bilin_update_q {d : ℕ} (p q c : Fin (d + 2) → ℝ) (j : Fin d) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
        (p k.castSucc * Function.update q j.castSucc.succ t k.castSucc -
          p k.succ * Function.update q j.castSucc.succ t k.succ) * c k.succ)
      (((c j.succ.succ - c j.castSucc.succ) / 2) * p j.castSucc.succ) t₀ := by
  let idx := j.castSucc.succ
  have hterm (k : Fin (d + 1)) : HasDerivAt (fun t ↦
      (p k.castSucc * Function.update q idx t k.castSucc -
        p k.succ * Function.update q idx t k.succ) * c k.succ)
      (((if k.castSucc = idx then p k.castSucc else 0) -
        (if k.succ = idx then p k.succ else 0)) * c k.succ) t₀ := by
    have hk1 : HasDerivAt (fun t ↦ Function.update q idx t k.castSucc)
        (if k.castSucc = idx then 1 else 0) t₀ := by
      by_cases h : k.castSucc = idx
      · simp only [h, ↓reduceIte, Function.update_self]; exact hasDerivAt_id _
      · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hasDerivAt_const _ _
    have hk2 : HasDerivAt (fun t ↦ Function.update q idx t k.succ)
        (if k.succ = idx then 1 else 0) t₀ := by
      by_cases h : k.succ = idx
      · simp only [h, ↓reduceIte, Function.update_self]; exact hasDerivAt_id _
      · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hasDerivAt_const _ _
    have h1 := hk1.const_mul (p k.castSucc)
    have h2 := hk2.const_mul (p k.succ)
    convert (h1.sub h2).mul_const (c k.succ) using 1
    split_ifs <;> ring
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k).const_mul (1 / 2 : ℝ)
  refine hsum.congr_deriv ?_
  have hs1 : ∑ k : Fin (d + 1), (if k.castSucc = idx then p k.castSucc else 0) * c k.succ =
      p idx * c j.succ.succ := by
    rw [Finset.sum_eq_single j.succ]
    · have heq : (j.succ : Fin (d + 1)).castSucc = idx := rfl; simp [heq]
    · intro k _ hk; have hne : k.castSucc ≠ idx := fun h ↦ hk (Fin.ext (by
        have := congrArg Fin.val h; simpa [idx] using this))
      simp [hne]
    · simp
  have hs2 : ∑ k : Fin (d + 1), (if k.succ = idx then p k.succ else 0) * c k.succ =
      p idx * c idx := by
    rw [Finset.sum_eq_single j.castSucc]
    · have heq : (j.castSucc : Fin (d + 1)).succ = idx := rfl; simp [heq]
    · intro k _ hk; have hne : k.succ ≠ idx := fun h ↦ hk (Fin.ext (by
        have := congrArg Fin.val h; simpa [idx] using this))
      simp [hne]
    · simp
  simp_rw [sub_mul, Finset.sum_sub_distrib, hs1, hs2]
  ring

private lemma hasDerivAt_barPsiRd_q_at {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (γSq s : ℝ) (j : Fin d) {t₀ : ℝ}
    (hlo : q j.succ.succ < t₀) (hhi : t₀ < q j.castSucc.castSucc) :
    HasDerivAt (fun t ↦ barPsiRd α d p (Function.update q j.castSucc.succ t) c γSq s)
      (barPsiRdQDeriv p (Function.update q j.castSucc.succ t₀) c j) t₀ := by
  let idx := j.castSucc.succ
  have hfn : (fun t ↦ barPsiRd α d p (Function.update q idx t) c γSq s) =
      fun t ↦ (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
          (p k.castSucc * Function.update q idx t k.castSucc -
            p k.succ * Function.update q idx t k.succ) * c k.succ -
        phiBin d (Function.update q idx t) c - sflRdtSphQuad α d p c γSq s := by
    ext t; rw [barPsiRd_def]
  rw [hfn]
  have hb := hasDerivAt_bilin_update_q p q c j t₀
  have hp := hasDerivAt_phiBin_q h j hlo hhi
  have hs := hasDerivAt_const t₀ (sflRdtSphQuad α d p c γSq s)
  refine ((hb.sub hp).sub hs).congr_deriv ?_
  rw [barPsiRdQDeriv_def]
  have hupd_p : p idx = p j.castSucc.succ := rfl
  rw [hupd_p]; ring

/-- Exact interior `q`-derivative of `barPsiRd` at any strictly interior overlap coordinate
`q j.succ.succ < q j.castSucc.succ < q j.castSucc.castSucc`. -/
theorem hasDerivAt_barPsiRd_q {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (γSq s : ℝ) (j : Fin d)
    (hlo : q j.succ.succ < q j.castSucc.succ) (hhi : q j.castSucc.succ < q j.castSucc.castSucc) :
    HasDerivAt (fun t ↦ barPsiRd α d p (Function.update q j.castSucc.succ t) c γSq s)
      (barPsiRdQDeriv p q c j) (q j.castSucc.succ) := by
  have hd := hasDerivAt_barPsiRd_q_at α h γSq s j hlo hhi
  rwa [Function.update_eq_self] at hd

private lemma continuous_barPsiRd_update_q {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (γSq s : ℝ) (j : Fin d) :
    Continuous (fun t ↦ barPsiRd α d p (Function.update q j.castSucc.succ t) c γSq s) := by
  let idx := j.castSucc.succ
  have hfn : (fun t ↦ barPsiRd α d p (Function.update q idx t) c γSq s) =
      fun t ↦ (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
          (p k.castSucc * Function.update q idx t k.castSucc -
            p k.succ * Function.update q idx t k.succ) * c k.succ -
        phiBin d (Function.update q idx t) c - sflRdtSphQuad α d p c γSq s := by
    ext t; rw [barPsiRd_def]
  rw [hfn]
  have hb_term (k : Fin (d + 1)) : Continuous (fun t ↦
      (p k.castSucc * Function.update q idx t k.castSucc -
        p k.succ * Function.update q idx t k.succ) * c k.succ) := by
    have hk1 : Continuous (fun t ↦ Function.update q idx t k.castSucc) := by
      by_cases hk : k.castSucc = idx
      · simp only [hk, Function.update_self]; exact continuous_id
      · simp only [hk, ne_eq, not_false_eq_true, Function.update_of_ne]; exact continuous_const
    have hk2 : Continuous (fun t ↦ Function.update q idx t k.succ) := by
      by_cases hk : k.succ = idx
      · simp only [hk, Function.update_self]; exact continuous_id
      · simp only [hk, ne_eq, not_false_eq_true, Function.update_of_ne]; exact continuous_const
    exact ((continuous_const.mul hk1).sub (continuous_const.mul hk2)).mul continuous_const
  have hb_cont : Continuous (fun t ↦ (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
      (p k.castSucc * Function.update q idx t k.castSucc -
        p k.succ * Function.update q idx t k.succ) * c k.succ) := by
    refine continuous_const.mul ?_
    induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert k S hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact (hb_term k).add ih
  have hp_cont : Continuous (fun t ↦ phiBin d (Function.update q idx t) c) := by
    rw [continuous_iff_seqContinuous]
    intro u t hu
    refine tendsto_phiBin_of_tendsto h.c_inner_pos ?_ tendsto_const_nhds
    rw [tendsto_pi_nhds]; intro i
    by_cases hi : i = idx
    · subst hi; simpa [Function.update_self] using hu
    · simp [Function.update_of_ne hi]
  exact (hb_cont.sub hp_cont).sub continuous_const

/-- One-sided interval derivative of `barPsiRd` with respect to `q (j.castSucc.succ)` on the
admissible monotone interval `[q (j.succ.succ), q (j.castSucc.castSucc)]` (including endpoints). -/
theorem hasDerivWithinAt_barPsiRd_q {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (γSq s : ℝ) (j : Fin d) :
    HasDerivWithinAt (fun t ↦ barPsiRd α d p (Function.update q j.castSucc.succ t) c γSq s)
      (barPsiRdQDeriv p q c j)
      (Icc (q j.succ.succ) (q j.castSucc.castSucc))
      (q j.castSucc.succ) := by
  let idx := j.castSucc.succ
  let a := q j.succ.succ
  let b := q j.castSucc.castSucc
  have hx_mem : q idx ∈ Icc a b :=
    ⟨h.2.2.2.2.2.1 (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_succ j)),
      h.2.2.2.2.2.1 (Fin.castSucc_le_succ j.castSucc)⟩
  rcases eq_or_lt_of_le (hx_mem.1.trans hx_mem.2) with heq | hlt
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have hset : Icc a b \ {q idx} = ∅ := by
      ext y; simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and, not_not]
      intro ⟨hy1, hy2⟩
      have hx_eq : q idx = a := le_antisymm (heq ▸ hx_mem.2) hx_mem.1
      have hy_eq : y = a := le_antisymm (heq ▸ hy2) hy1
      exact hy_eq.trans hx_eq.symm
    rw [hset, nhdsWithin_empty]; exact tendsto_bot
  · let g : ℝ → ℝ := fun t ↦ barPsiRd α d p (Function.update q idx t) c γSq s
    let g' : ℝ → ℝ := fun t ↦ barPsiRdQDeriv p (Function.update q idx t) c j
    have hg_cont : ContinuousOn g (Icc a b) :=
      (continuous_barPsiRd_update_q α h γSq s j).continuousOn
    have hg'_cont : ContinuousOn g' (Icc a b) := by
      have h1 := continuousOn_ovlpPFormula_update_q h j
      have hsub : ContinuousOn (fun t ↦ ovlpPFormula d (Function.update q idx t) c j - p idx)
          (Icc a b) := h1.sub continuousOn_const
      exact continuousOn_const.mul hsub
    have hg_diff : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t := fun t ht ↦
      hasDerivAt_barPsiRd_q_at α h γSq s j ht.1 ht.2
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hg'_cont (q idx) hx_mem) ε hε
    refine ⟨δ, hδ_pos, fun t ⟨ht_mem, ht_ne⟩ hdist ↦ ?_⟩
    rw [Set.mem_singleton_iff] at ht_ne
    have hslope_eq : ∃ ξ ∈ Icc a b, |ξ - q idx| < δ ∧ g' ξ = slope g (q idx) t := by
      rcases lt_or_gt_of_ne ht_ne with h_lt | h_gt
      · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g g' h_lt
          (hg_cont.mono (Set.Icc_subset_Icc ht_mem.1 hx_mem.2))
          (fun u hu ↦ hg_diff u ⟨lt_of_le_of_lt ht_mem.1 hu.1, lt_of_lt_of_le hu.2 hx_mem.2⟩)
        refine ⟨ξ, ⟨le_trans ht_mem.1 hξ.1.le, le_trans hξ.2.le hx_mem.2⟩, ?_, ?_⟩
        · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h_lt)] at hdist
          rw [abs_of_neg (sub_neg.mpr hξ.2)]; linarith [hξ.1]
        · dsimp only [idx]
          rw [slope_def_field, hmv]
          field_simp [sub_ne_zero.mpr h_lt.ne, sub_ne_zero.mpr h_lt.ne']; ring
      · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g g' h_gt
          (hg_cont.mono (Set.Icc_subset_Icc hx_mem.1 ht_mem.2))
          (fun u hu ↦ hg_diff u ⟨lt_of_le_of_lt hx_mem.1 hu.1, lt_of_lt_of_le hu.2 ht_mem.2⟩)
        refine ⟨ξ, ⟨le_trans hx_mem.1 hξ.1.le, le_trans hξ.2.le ht_mem.2⟩, ?_, ?_⟩
        · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h_gt)] at hdist
          rw [abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2]
        · dsimp only [idx]; rw [slope_def_field, hmv]
    obtain ⟨ξ, hξ_mem, hξ_dist, hξ_eq⟩ := hslope_eq
    have h_upd : g' (q idx) = barPsiRdQDeriv p q c j := by
      dsimp only [g']; rw [Function.update_eq_self]
    rw [Real.dist_eq, ← hξ_eq, ← h_upd]
    exact hδ hξ_mem (by simpa [Real.dist_eq] using hξ_dist)

end Papers.arxiv_2312_00071
