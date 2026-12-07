module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.InfiniteLLowerProb
public import Papers.arxiv_2305_04378.InfiniteLUpper

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Infinite L-Shaped Young Diagrams: Critical Lower Bound and `\label{thm-L-infinite}`

This module completes Section `\label{sec-L-infinite}` and proves `\label{thm-L-infinite}` under
standard Lean axioms for the infinite L-shaped zero-set `infiniteLZeroSet r s₁ s₂` with minimal
counts `(0, r)` and `(s₁, s₂)`:

1. **Lateral-path counting and `\label{lemma-L-inf-lb6}`**: backwards encoding of self-avoiding
   `lb5` paths giving the `C(R)^j * C(s, j) * p^{s₂ j}` bound, Stirling/geometric tail bound,
   origin-color probability bounds, and the sharp stochastic lower bound
   `stochGe_crossOriginHitTime_infiniteLZeroSet` ($T \gtrsim p^{-\gamma}$) and
   `isLowerPower_infiniteLZeroSet` for all `1 ≤ s₁`, `1 ≤ s₂ < r`, and `1 ≤ ρ`.
2. **Main theorem `\label{thm-L-infinite}`**: combines `InfiniteLUpper` (upper bound under
   `s₁ ≤ ρ`) with `stochGe_crossOriginHitTime_infiniteLZeroSet` to establish
   `stochAsymp_crossOriginHitTime_infiniteLZeroSet` ($T \asymp p^{-\gamma}$), `thm_L_infinite`,
   and `thm_L_infinite_of_isSupercriticalCrossRange`.

## Main declarations

- `Papers.arxiv_2305_04378.stochGe_crossOriginHitTime_infiniteLZeroSet`,
- `Papers.arxiv_2305_04378.isLowerPower_infiniteLZeroSet`,
- `Papers.arxiv_2305_04378.stochAsymp_crossOriginHitTime_infiniteLZeroSet`,
- `Papers.arxiv_2305_04378.thm_L_infinite`,
- `Papers.arxiv_2305_04378.thm_L_infinite_of_isSupercriticalCrossRange`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- `\label{lemma-L-inf-lb6}` (lines 3256–3298): `stochGe_crossOriginHitTime_infiniteLZeroSet`,
  `isLowerPower_infiniteLZeroSet`.
- `\label{thm-L-infinite}` (lines 546–552, proof at lines 3299–3303):
  `stochAsymp_crossOriginHitTime_infiniteLZeroSet`, `thm_L_infinite`,
  `thm_L_infinite_of_isSupercriticalCrossRange`.

## Formalization Notes

See `README.md#formalization-notes` and `InfiniteLUpper.lean`: the upper bound and hence
`\label{thm-L-infinite}` require the range condition `s₁ ≤ ρ` (whereas the lower bound
`\label{lemma-L-inf-lb6}` holds for all `1 ≤ s₁`, `1 ≤ s₂ < r`, and `1 ≤ ρ`).
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics ENNReal Finset unitInterval

/-! ### 1. Lateral-path counting, origin color bounds, and `\label{lemma-L-inf-lb6}` -/

section PathCountingAndLB6

private def infLPathConst (r s₂ ρ : ℕ) : ℕ :=
  4 * (10 * infLBlueRad r ρ + 1) ^ 2 * (4 * infLBlueRad r ρ + 1) ^ (2 * s₂)

private def existsLB5PathEvent (r s₂ ρ A H : ℕ) (x : ℤ × ℤ) (s j : ℕ) : Set (Set (ℤ × ℤ)) :=
  {ξ₀ | ∃ ys : Fin (s + 1) → ℤ × ℤ, ∃ isLat : Fin s → Bool, ∃ W : Fin s → Finset (ℤ × ℤ),
    IsInfLLB5Path r s₂ ρ A H ξ₀ x s ys isLat W ∧
    #(Finset.univ.filter (fun i : Fin s ↦ isLat i = true)) = j}

private lemma probReal_existsLB5PathEvent_le {r s₂ ρ A H : ℕ} (x : ℤ × ℤ) {s j : ℕ}
    (hj : 1 ≤ j) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (existsLB5PathEvent r s₂ ρ A H x s j) ≤
      (s.choose j : ℝ) * ((infLPathConst r s₂ ρ : ℝ) ^ j) * (p : ℝ) ^ (s₂ * j) := by
  classical
  let R := infLBlueRad r ρ
  let Box5 : Finset (ℤ × ℤ) :=
    Finset.Icc (-(5 * (R : ℤ))) (5 * (R : ℤ)) ×ˢ Finset.Icc (-(5 * (R : ℤ))) (5 * (R : ℤ))
  let Box2 : Finset (ℤ × ℤ) :=
    Finset.Icc (-(2 * (R : ℤ))) (2 * (R : ℤ)) ×ˢ Finset.Icc (-(2 * (R : ℤ))) (2 * (R : ℤ))
  have hB5 : #Box5 = (10 * R + 1) ^ 2 := by
    dsimp only [Box5]; rw [Finset.card_product, Int.card_Icc, sq]
    rw [show 5 * (R : ℤ) + 1 - -(5 * (R : ℤ)) = ((10 * R + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  have hB2 : #Box2 = (4 * R + 1) ^ 2 := by
    dsimp only [Box2]; rw [Finset.card_product, Int.card_Icc, sq]
    rw [show 2 * (R : ℤ) + 1 - -(2 * (R : ℤ)) = ((4 * R + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  let SubJ := {J : Finset (Fin s) // #J = j}
  let Code := SubJ × (Fin (j + 1) → Bool) × (Fin j → Box5) × (Fin j → Fin s₂ → Box2)
  let rank : Finset (Fin s) → Fin s → ℕ := fun J k ↦ #(J.filter (fun m ↦ m < k))
  have hrank_lt : ∀ (J : SubJ) (k : Fin s), rank J.1 k < j + 1 := fun J k ↦ by
    dsimp only [rank]
    have : #(J.1.filter (fun m ↦ m < k)) ≤ #J.1 := Finset.card_le_card (Finset.filter_subset _ _)
    rw [J.2] at this; omega
  let reconstructAux (c : Code) : ℕ → ℤ × ℤ :=
    Nat.rec x fun d next ↦
      if hds : d + 1 ≤ s then
        let idx : Fin s := ⟨s - (d + 1), by omega⟩
        if h : idx ∈ c.1.1 then
          let eJ : Fin j ≃o c.1.1 := c.1.1.orderIsoOfFin c.1.2
          let δ := (c.2.2.1 (eJ.symm ⟨idx, h⟩)).1
          (next.1 + δ.1, next.2 + δ.2)
        else
          let sg : ℤ := if c.2.1 ⟨rank c.1.1 idx, hrank_lt c.1 idx⟩ then 1 else -1
          (next.1, next.2 - sg)
      else next
  let recon (c : Code) (i : Fin (s + 1)) : ℤ × ℤ :=
    reconstructAux c (s - i.1)
  let candSet (c : Code) : Finset (ℤ × ℤ) :=
    let eJ : Fin j ≃o c.1.1 := c.1.1.orderIsoOfFin c.1.2
    Finset.univ.biUnion fun m : Fin j ↦
      Finset.univ.image fun a : Fin s₂ ↦
        let pt := recon c (eJ m).1.succ
        let off := (c.2.2.2 m a).1
        (pt.1 + off.1, pt.2 + off.2)
  let GoodCodes : Finset Code := Finset.univ.filter fun c ↦ #(candSet c) = s₂ * j
  have hsub : existsLB5PathEvent r s₂ ρ A H x s j ⊆
      ⋃ c ∈ GoodCodes, {ξ₀ | (candSet c : Set (ℤ × ℤ)) ⊆ ξ₀} := by
    intro ξ₀ ⟨ys, isLat, W, h5, hJcard⟩
    have h5' := (isInfLLB5Path_def ..).mp h5
    let J : Finset (Fin s) := Finset.univ.filter fun i ↦ isLat i = true
    let Jsub : SubJ := ⟨J, hJcard⟩
    let eJ : Fin j ≃o J := J.orderIsoOfFin hJcard
    let runDir : Fin (j + 1) → Bool := fun r ↦
      if h : ∃ k : Fin s, k ∉ J ∧ rank J k = r.1 then
        decide ((ys (Classical.choose h).succ).2 - (ys (Classical.choose h).castSucc).2 = 1)
      else true
    have hrun_const : ∀ k : Fin s, k ∉ J →
        (ys k.succ).2 - (ys k.castSucc).2 =
          if runDir ⟨rank J k, hrank_lt Jsub k⟩ then 1 else -1 := by
      have hsame_dir : ∀ k₁ k₂ : Fin s, k₁ ≤ k₂ → k₁ ∉ J → k₂ ∉ J → rank J k₁ = rank J k₂ →
          (ys k₁.succ).2 - (ys k₁.castSucc).2 = (ys k₂.succ).2 - (ys k₂.castSucc).2 := by
        intro k₁ k₂ hle hk₁ hk₂ hrk
        have hnoJ : ∀ m : Fin s, k₁ ≤ m → m ≤ k₂ → m ∉ J := by
          intro m h1 h2 hmJ
          rcases eq_or_lt_of_le h2 with rfl | hmlt
          · exact hk₂ hmJ
          · have hsubF : J.filter (· < k₁) ⊆ J.filter (· < k₂) := fun z hz ↦ by
              simp only [Finset.mem_filter] at hz ⊢
              exact ⟨hz.1, lt_of_lt_of_le hz.2 hle⟩
            have hmem : m ∈ J.filter (· < k₂) := Finset.mem_filter.mpr ⟨hmJ, hmlt⟩
            have hnot : m ∉ J.filter (· < k₁) := fun h ↦
              not_lt_of_ge h1 (Finset.mem_filter.mp h).2
            have hlt_c : #(J.filter (· < k₁)) < #(J.filter (· < k₂)) :=
              Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨hsubF, fun heq ↦ hnot (heq ▸ hmem)⟩)
            exact absurd hrk (ne_of_lt hlt_c)
        have hstep_eq : ∀ d : ℕ, ∀ (hd : k₁.1 + d ≤ k₂.1),
            (ys ⟨k₁.1 + d + 1, by omega⟩).2 - (ys ⟨k₁.1 + d, by omega⟩).2 =
              (ys k₁.succ).2 - (ys k₁.castSucc).2 := by
          intro d
          induction d with
          | zero => intro _; rfl
          | succ d ih =>
            intro hd
            have hprev := ih (by omega)
            let a : Fin s := ⟨k₁.1 + d, by omega⟩
            let b : Fin s := ⟨k₁.1 + d + 1, by omega⟩
            have ha_nJ : a ∉ J :=
              hnoJ a (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))
            have hb_nJ : b ∉ J :=
              hnoJ b (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))
            have ha_f : isLat a = false := by
              cases h : isLat a
              · rfl
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩) ha_nJ
            have hb_f : isLat b = false := by
              cases h : isLat b
              · rfl
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩) hb_nJ
            have hva := h5'.2.2.2.1 a; simp only [ha_f, ↓reduceIte] at hva
            have hvb := h5'.2.2.2.1 b; simp only [hb_f, ↓reduceIte] at hvb
            have hab_ne : ys b.succ ≠ ys a.castSucc := fun heq ↦ by
              have hfin := h5'.2.2.1 heq
              have := congrArg Fin.val hfin; simp [a, b] at this; omega
            have hsame : (ys b.succ).2 - (ys b.castSucc).2 =
                (ys a.succ).2 - (ys a.castSucc).2 := by
              have ha1 : (ys a.succ).2 - (ys a.castSucc).2 = 1 ∨
                  (ys a.succ).2 - (ys a.castSucc).2 = -1 := abs_eq (by norm_num) |>.mp hva.2
              have hb1 : (ys b.succ).2 - (ys b.castSucc).2 = 1 ∨
                  (ys b.succ).2 - (ys b.castSucc).2 = -1 := abs_eq (by norm_num) |>.mp hvb.2
              have hba : b.castSucc = a.succ := Fin.ext rfl
              rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2
              · omega
              · exfalso; apply hab_ne
                refine Prod.ext (hvb.1.trans (hba ▸ hva.1)) ?_
                rw [hba] at h2; omega
              · exfalso; apply hab_ne
                refine Prod.ext (hvb.1.trans (hba ▸ hva.1)) ?_
                rw [hba] at h2; omega
              · omega
            exact hsame.trans hprev
        have := hstep_eq (k₂.1 - k₁.1) (by omega)
        have h1 : (⟨k₁.1 + (k₂.1 - k₁.1) + 1, by omega⟩ : Fin (s + 1)) = k₂.succ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨k₁.1 + (k₂.1 - k₁.1), by omega⟩ : Fin (s + 1)) = k₂.castSucc :=
          Fin.ext (by dsimp; omega)
        rw [h1, h2] at this; exact this.symm
      intro k hk
      have hex : ∃ k' : Fin s, k' ∉ J ∧ rank J k' = rank J k := ⟨k, hk, rfl⟩
      let k0 := Classical.choose hex
      have hk0 := Classical.choose_spec hex
      have heq_d : (ys k.succ).2 - (ys k.castSucc).2 = (ys k0.succ).2 - (ys k0.castSucc).2 := by
        rcases le_total k k0 with hle | hle
        · exact hsame_dir k k0 hle hk hk0.1 hk0.2.symm
        · exact (hsame_dir k0 k hle hk0.1 hk hk0.2).symm
      have hk_f : isLat k = false := by
        cases h : isLat k
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩) hk
      have hvk := h5'.2.2.2.1 k; simp only [hk_f, ↓reduceIte] at hvk
      have h1 : (ys k.succ).2 - (ys k.castSucc).2 = 1 ∨
          (ys k.succ).2 - (ys k.castSucc).2 = -1 := abs_eq (by norm_num) |>.mp hvk.2
      have hrd : runDir ⟨rank J k, hrank_lt Jsub k⟩ =
          decide ((ys k0.succ).2 - (ys k0.castSucc).2 = 1) := by
        simp only [runDir, k0, hex, ↓reduceDIte]
      rw [hrd, ← heq_d]
      rcases h1 with h | h <;> simp [h]
    let delta : Fin j → Box5 := fun m ↦
      let k := (eJ m).1
      have hk : isLat k = true := (Finset.mem_filter.mp (eJ m).2).2
      have hst := h5'.2.2.2.1 k
      have hst' : |(ys k.succ).1 - (ys k.castSucc).1| ≤ (5 * R : ℤ) ∧
          |(ys k.succ).2 - (ys k.castSucc).2| ≤ (5 * R : ℤ) := by
        simp only [hk, Bool.true_eq_false, ↓reduceIte] at hst; exact ⟨hst.1, hst.2.1⟩
      ⟨((ys k.castSucc).1 - (ys k.succ).1, (ys k.castSucc).2 - (ys k.succ).2),
        Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr (by simp only [abs_le] at hst'; omega),
           Finset.mem_Icc.mpr (by simp only [abs_le] at hst'; omega)⟩⟩
    let eW : ∀ m : Fin j, Fin s₂ ≃ W (eJ m).1 := fun m ↦
      have hk : isLat (eJ m).1 = true := (Finset.mem_filter.mp (eJ m).2).2
      have hst := h5'.2.2.2.1 (eJ m).1
      have hWcard : #(W (eJ m).1) = s₂ := by
        simp only [hk, Bool.true_eq_false, ↓reduceIte] at hst; exact hst.2.2.1
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hWcard])).symm
    let witOff : Fin j → Fin s₂ → Box2 := fun m a ↦
      let k := (eJ m).1
      have hk : isLat k = true := (Finset.mem_filter.mp (eJ m).2).2
      have hst := h5'.2.2.2.1 k
      have hWbnd : ∀ z ∈ W k, |z.1 - (ys k.succ).1| ≤ (2 * R : ℤ) ∧
          |z.2 - (ys k.succ).2| ≤ (2 * R : ℤ) := by
        simp only [hk, Bool.true_eq_false, ↓reduceIte] at hst; exact hst.2.2.2.2
      let z := (eW m a).1
      have hzb := hWbnd z (eW m a).2
      ⟨(z.1 - (ys k.succ).1, z.2 - (ys k.succ).2),
        Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr (by simp only [abs_le] at hzb; omega),
           Finset.mem_Icc.mpr (by simp only [abs_le] at hzb; omega)⟩⟩
    let c : Code := (Jsub, runDir, delta, witOff)
    have hrecon : ∀ d (hd : d ≤ s), reconstructAux c d = ys ⟨s - d, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd
        exact h5'.2.1.symm
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        dsimp only [reconstructAux] at hprev ⊢
        simp only [hd, ↓reduceDIte, hprev]
        let idx : Fin s := ⟨s - (d + 1), by omega⟩
        have hidx_succ : idx.succ = ⟨s - d, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
        have hidx_cast : idx.castSucc = ⟨s - (d + 1), by omega⟩ := Fin.ext rfl
        by_cases hmem : idx ∈ J
        · have hmem' : (⟨s - (d + 1), by omega⟩ : Fin s) ∈ c.1.1 := hmem
          simp only [hmem', ↓reduceDIte]
          have heq_k : (J.orderIsoOfFin hJcard
              ((J.orderIsoOfFin hJcard).symm ⟨idx, hmem⟩)).1 = idx := by
            simp
          dsimp only [c, Jsub, delta, eJ]
          change ((ys ⟨s - d, by omega⟩).1 +
              ((ys (J.orderIsoOfFin hJcard
                  ((J.orderIsoOfFin hJcard).symm ⟨idx, hmem⟩)).1.castSucc).1 -
                (ys (J.orderIsoOfFin hJcard
                  ((J.orderIsoOfFin hJcard).symm ⟨idx, hmem⟩)).1.succ).1),
            (ys ⟨s - d, by omega⟩).2 +
              ((ys (J.orderIsoOfFin hJcard
                  ((J.orderIsoOfFin hJcard).symm ⟨idx, hmem⟩)).1.castSucc).2 -
                (ys (J.orderIsoOfFin hJcard
                  ((J.orderIsoOfFin hJcard).symm ⟨idx, hmem⟩)).1.succ).2)) =
            ys ⟨s - (d + 1), by omega⟩
          rw [heq_k, hidx_succ, hidx_cast]
          ext <;> dsimp <;> omega
        · have hmem' : (⟨s - (d + 1), by omega⟩ : Fin s) ∉ c.1.1 := hmem
          simp only [hmem', ↓reduceDIte]
          have hk_f : isLat idx = false := by
            cases h : isLat idx
            · rfl
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, h⟩) hmem
          have hvk := h5'.2.2.2.1 idx; simp only [hk_f, ↓reduceIte] at hvk
          have hdy := hrun_const idx hmem
          rw [hidx_succ, hidx_cast] at hvk hdy
          dsimp only [c, Jsub]
          change ((ys ⟨s - d, by omega⟩).1,
            (ys ⟨s - d, by omega⟩).2 -
              (if runDir ⟨rank J idx, hrank_lt Jsub idx⟩ = true then (1 : ℤ) else -1)) =
            ys ⟨s - (d + 1), by omega⟩
          rw [← hdy]
          ext <;> dsimp <;> omega
    have hrecon_eq : ∀ i : Fin (s + 1), recon c i = ys i := fun i ↦ by
      dsimp only [recon]; rw [hrecon (s - i.1) (Nat.sub_le s i.1)]
      congr 1; ext; dsimp; omega
    have hcand_eq : candSet c = J.biUnion W := by
      ext z
      simp only [candSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        hrecon_eq]
      constructor
      · rintro ⟨m, a, rfl⟩
        refine ⟨(eJ m).1, (eJ m).2, ?_⟩
        dsimp only [c, witOff]
        have hpt : ((ys (eJ m).1.succ).1 + ((eW m a).1.1 - (ys (eJ m).1.succ).1),
            (ys (eJ m).1.succ).2 + ((eW m a).1.2 - (ys (eJ m).1.succ).2)) = (eW m a).1 := by
          ext <;> dsimp <;> omega
        rw [hpt]; exact (eW m a).2
      · rintro ⟨k, hkJ, hzW⟩
        let m : Fin j := eJ.symm ⟨k, hkJ⟩
        have hm_eq : (eJ m).1 = k := congrArg Subtype.val (eJ.apply_symm_apply ⟨k, hkJ⟩)
        refine ⟨m, (eW m).symm ⟨z, hm_eq.symm ▸ hzW⟩, ?_⟩
        dsimp only [c, witOff]
        have hweq : (eW m ((eW m).symm ⟨z, hm_eq.symm ▸ hzW⟩)).1 = z :=
          congrArg Subtype.val ((eW m).apply_symm_apply ⟨z, hm_eq.symm ▸ hzW⟩)
        change ((ys (eJ m).1.succ).1 +
            ((eW m ((eW m).symm ⟨z, hm_eq.symm ▸ hzW⟩)).1.1 - (ys (eJ m).1.succ).1),
          (ys (eJ m).1.succ).2 +
            ((eW m ((eW m).symm ⟨z, hm_eq.symm ▸ hzW⟩)).1.2 - (ys (eJ m).1.succ).2)) = z
        rw [hweq]; ext <;> dsimp <;> omega
    have hcand_card : #(candSet c) = s₂ * j := by
      rw [hcand_eq, Finset.card_biUnion]
      · have hsum : ∑ k ∈ J, #(W k) = ∑ _k ∈ J, s₂ := Finset.sum_congr rfl fun k hk ↦ by
          have hk' : isLat k = true := (Finset.mem_filter.mp hk).2
          have hst := h5'.2.2.2.1 k; simp only [hk', Bool.true_eq_false, ↓reduceIte] at hst
          exact hst.2.2.1
        rw [hsum, Finset.sum_const, hJcard, smul_eq_mul, mul_comm]
      · intro k₁ hk₁ k₂ hk₂ hne
        exact h5'.2.2.2.2 k₁ k₂ hne (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2
    have hcand_sub : (candSet c : Set (ℤ × ℤ)) ⊆ ξ₀ := by
      rw [hcand_eq]; intro z hz
      rw [Finset.mem_coe, Finset.mem_biUnion] at hz
      obtain ⟨k, hkJ, hzW⟩ := hz
      have hk' : isLat k = true := (Finset.mem_filter.mp hkJ).2
      have hst := h5'.2.2.2.1 k; simp only [hk', Bool.true_eq_false, ↓reduceIte] at hst
      exact (hst.2.2.2.1 hzW).1
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcand_card⟩, hcand_sub⟩
  have hcard_code : Fintype.card Code ≤ s.choose j * (infLPathConst r s₂ ρ) ^ j := by
    have hSubJ : Fintype.card SubJ = s.choose j := by
      have e : SubJ ≃ (Finset.univ : Finset (Fin s)).powersetCard j :=
        { toFun := fun J ↦ ⟨J.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, J.2⟩⟩
          invFun := fun J ↦ ⟨J.1, (Finset.mem_powersetCard.mp J.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
    have h2 : 2 ^ (j + 1) ≤ 4 ^ j := by
      have hle : j + 1 ≤ 2 * j := by omega
      calc 2 ^ (j + 1) ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) hle
        _ = 4 ^ j := by rw [pow_mul]; norm_num
    simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_coe, hSubJ, hB5, hB2]
    have heq : 4 ^ j * ((10 * R + 1) ^ 2) ^ j * (((4 * R + 1) ^ 2) ^ s₂) ^ j =
        (infLPathConst r s₂ ρ) ^ j := by
      dsimp only [infLPathConst, R]
      rw [mul_pow, mul_pow, ← pow_mul]
      congr 1; rw [← pow_mul, ← pow_mul, ← pow_mul, mul_assoc]
    calc s.choose j * (2 ^ (j + 1) * (((10 * R + 1) ^ 2) ^ j * (((4 * R + 1) ^ 2) ^ s₂) ^ j))
        ≤ s.choose j * (4 ^ j * (((10 * R + 1) ^ 2) ^ j * (((4 * R + 1) ^ 2) ^ s₂) ^ j)) := by
          gcongr
      _ = s.choose j * (4 ^ j * ((10 * R + 1) ^ 2) ^ j * (((4 * R + 1) ^ 2) ^ s₂) ^ j) := by ring
      _ = s.choose j * (infLPathConst r s₂ ρ) ^ j := by rw [heq]
  calc (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (existsLB5PathEvent r s₂ ρ A H x s j)
      ≤ ∑ c ∈ GoodCodes,
          (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | (candSet c : Set (ℤ × ℤ)) ⊆ ξ₀} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ = (#GoodCodes : ℝ) * (p : ℝ) ^ (s₂ * j) := by
        have hterm : ∀ c ∈ GoodCodes,
            (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | (candSet c : Set (ℤ × ℤ)) ⊆ ξ₀} =
              (p : ℝ) ^ (s₂ * j) := fun c hc ↦ by
          rw [setBernoulli_real_subset_finset p (Set.subset_univ (candSet c : Set (ℤ × ℤ))),
            (Finset.mem_filter.mp hc).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (s.choose j : ℝ) * ((infLPathConst r s₂ ρ : ℝ) ^ j) * (p : ℝ) ^ (s₂ * j) := by
        have hle : #GoodCodes ≤ s.choose j * (infLPathConst r s₂ ρ) ^ j :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using hcard_code)
        have hleR : (#GoodCodes : ℝ) ≤ (s.choose j : ℝ) * ((infLPathConst r s₂ ρ : ℝ) ^ j) := by
          exact_mod_cast hle
        exact mul_le_mul_of_nonneg_right hleR (pow_nonneg p.2.1 _)

private lemma choose_le_exp_div_pow {s j : ℕ} (hj : 1 ≤ j) :
    (s.choose j : ℝ) ≤ (Real.exp 1 * (s : ℝ) / (j : ℝ)) ^ j := by
  have hdesc : (s.choose j : ℝ) * (j.factorial : ℝ) ≤ (s : ℝ) ^ j := by
    have hnat : s.choose j * j.factorial ≤ s ^ j := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow s j
    exact_mod_cast hnat
  have hexp : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ (Real.exp 1) ^ j := by
    have hsum : (j : ℝ) ^ j / (j.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (j + 1), (j : ℝ) ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k ↦ (j : ℝ) ^ k / (k.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j))
    have hle := hsum.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg j) (j + 1))
    rw [← Real.exp_nat_mul, mul_one]; exact hle
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  calc (s.choose j : ℝ)
      ≤ (s : ℝ) ^ j / (j.factorial : ℝ) := (le_div_iff₀ hfac_pos).mpr hdesc
    _ = ((j : ℝ) ^ j / (j.factorial : ℝ)) * ((s : ℝ) / (j : ℝ)) ^ j := by
        rw [div_pow]; field_simp
    _ ≤ (Real.exp 1) ^ j * ((s : ℝ) / (j : ℝ)) ^ j :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (Real.exp 1 * (s : ℝ) / (j : ℝ)) ^ j := by
        rw [← mul_pow, mul_div_assoc]

private lemma probReal_existsLB5Path_tail_le {r s₂ ρ A H : ℕ} (x : ℤ × ℤ)
    {tN J₀ : ℕ} {D : ℝ}
    (hD : 2 * (infLPathConst r s₂ ρ : ℝ) * Real.exp 1 * (ρ : ℝ) ≤ D)
    (hJ₀_pos : 1 ≤ J₀) (p : unitInterval)
    (hJ₀_ge : D * (tN : ℝ) * (p : ℝ) ^ s₂ ≤ (J₀ : ℝ)) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      (⋃ s ∈ Finset.range (ρ * tN + 1), ⋃ j ∈ Finset.Icc J₀ s,
        existsLB5PathEvent r s₂ ρ A H x s j) ≤
      2 * ((ρ * tN + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ J₀ := by
  classical
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hterm : ∀ s ∈ Finset.range (ρ * tN + 1), ∀ j ∈ Finset.Icc J₀ s,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (existsLB5PathEvent r s₂ ρ A H x s j) ≤
        (1 / 2 : ℝ) ^ j := fun s hs j hj ↦ by
    have hs_le : s ≤ ρ * tN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hj_ge : J₀ ≤ j := (Finset.mem_Icc.mp hj).1
    have hj1 : 1 ≤ j := hJ₀_pos.trans hj_ge
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have h1 := probReal_existsLB5PathEvent_le (r := r) (s₂ := s₂) (ρ := ρ) (A := A) (H := H)
      (s := s) x hj1 p
    have h2 := choose_le_exp_div_pow (s := s) hj1
    have hratio : (infLPathConst r s₂ ρ : ℝ) * Real.exp 1 * (s : ℝ) * (p : ℝ) ^ s₂ / (j : ℝ) ≤
        1 / 2 := by
      rw [div_le_iff₀ hj_pos]
      have hsR : (s : ℝ) ≤ (ρ : ℝ) * (tN : ℝ) := by exact_mod_cast hs_le
      have hjR : D * (tN : ℝ) * (p : ℝ) ^ s₂ ≤ (j : ℝ) :=
        hJ₀_ge.trans (by exact_mod_cast hj_ge)
      calc (infLPathConst r s₂ ρ : ℝ) * Real.exp 1 * (s : ℝ) * (p : ℝ) ^ s₂
          ≤ (infLPathConst r s₂ ρ : ℝ) * Real.exp 1 * ((ρ : ℝ) * (tN : ℝ)) * (p : ℝ) ^ s₂ := by
            gcongr
        _ = ((infLPathConst r s₂ ρ : ℝ) * Real.exp 1 * (ρ : ℝ)) * ((tN : ℝ) * (p : ℝ) ^ s₂) := by
            ring
        _ ≤ (D / 2) * ((tN : ℝ) * (p : ℝ) ^ s₂) := by
            gcongr; linarith
        _ = (1 / 2 : ℝ) * (D * (tN : ℝ) * (p : ℝ) ^ s₂) := by ring
        _ ≤ (1 / 2 : ℝ) * (j : ℝ) := by gcongr
    have hpow_eq : (Real.exp 1 * (s : ℝ) / (j : ℝ)) ^ j *
        ((infLPathConst r s₂ ρ : ℝ) ^ j) * (p : ℝ) ^ (s₂ * j) =
        ((infLPathConst r s₂ ρ : ℝ) * Real.exp 1 * (s : ℝ) * (p : ℝ) ^ s₂ / (j : ℝ)) ^ j := by
      rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; ring
    exact h1.trans <| (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)).trans <|
      by rw [hpow_eq]; exact pow_le_pow_left₀ (by positivity) hratio j
  have hgeom : ∀ s : ℕ, ∑ j ∈ Finset.Icc J₀ s, (1 / 2 : ℝ) ^ j ≤ 2 * (1 / 2 : ℝ) ^ J₀ := fun s ↦ by
    by_cases hle : J₀ ≤ s
    · have hsum : ∑ j ∈ Finset.Icc J₀ s, (1 / 2 : ℝ) ^ j =
          (1 / 2 : ℝ) ^ J₀ * ∑ k ∈ Finset.range (s - J₀ + 1), (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ j - J₀) (fun j hj ↦ ?_) (fun a ha b hb hab ↦ ?_)
          (fun k hk ↦ ⟨k + J₀, Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hk; omega⟩, by omega⟩) (fun j hj ↦ ?_)
        · have := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega)
        · have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega
        · have hj' := Finset.mem_Icc.mp hj
          rw [← pow_add, Nat.add_sub_cancel' hj'.1]
      rw [hsum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hge0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s - J₀ + 1) := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ (s - J₀ + 1) - 1) / ((1 / 2 : ℝ) - 1) ≤ 2 := by
        have : ((1 / 2 : ℝ) ^ (s - J₀ + 1) - 1) / ((1 / 2 : ℝ) - 1) =
            2 * (1 - (1 / 2 : ℝ) ^ (s - J₀ + 1)) := by ring
        linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) J₀]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  calc (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        (⋃ s ∈ Finset.range (ρ * tN + 1), ⋃ j ∈ Finset.Icc J₀ s,
          existsLB5PathEvent r s₂ ρ A H x s j)
      ≤ ∑ s ∈ Finset.range (ρ * tN + 1), ∑ j ∈ Finset.Icc J₀ s, (1 / 2 : ℝ) ^ j :=
        (measureReal_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun s hs ↦
          (measureReal_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun j hj ↦ hterm s hs j hj
    _ ≤ ∑ _s ∈ Finset.range (ρ * tN + 1), 2 * (1 / 2 : ℝ) ^ J₀ :=
        Finset.sum_le_sum fun s _ ↦ hgeom s
    _ = 2 * ((ρ * tN + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ J₀ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma probReal_origin_colored_le {r s₁ s₂ ρ A H : ℕ}
    (hs₂ : 1 ≤ s₂) (hr : 1 ≤ r) (hρ : 1 ≤ ρ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | InfLE1 r s₁ ρ A H ξ₀ ∧ InfLE2 r ρ A H ξ₀ ∧
        (0, 0) ∈ infLColoredSet r s₁ s₂ ρ A H ξ₀} ≤
      (p : ℝ) + (infLSatConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r +
        ((2 * infLBlueRad r ρ + 1 : ℕ) : ℝ) * (p : ℝ) := by
  classical
  let R := infLBlueRad r ρ
  let rowWin : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hsub : {ξ₀ | InfLE1 r s₁ ρ A H ξ₀ ∧ InfLE2 r ρ A H ξ₀ ∧
      (0, 0) ∈ infLColoredSet r s₁ s₂ ρ A H ξ₀} ⊆
      ({ξ₀ | (({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∪
        {ξ₀ | IsInfLSaturatedLine r ρ A H ξ₀ 0}) ∪
      ⋃ c ∈ rowWin, {ξ₀ | (({(c, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} := by
    intro ξ₀ ⟨hE1, hE2, hcol⟩
    rw [infLColoredSet_def] at hcol
    rcases hcol with (hK | hR) | hB
    · exact Or.inl (Or.inl (by simpa using hK.1))
    · exact Or.inl (Or.inr ((mem_infLRedSet ..).mp hR).2.2)
    · right
      obtain ⟨⟨w, hwy, hwdist, hwenh⟩, _⟩ := infL_finalBlue_props hs₂ hr hρ hE1 hE2 hB
      have hwenh' := (isInfLEnhancedBlack_def ..).mp hwenh
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨w.1, Finset.mem_Icc.mpr (by rw [sub_zero, abs_lt] at hwdist; omega), ?_⟩
      simpa [show (w.1, (0 : ℤ)) = w from Prod.ext rfl hwy.symm] using hwenh'.1.1
  have h1 : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | (({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} = (p : ℝ) := by
    simpa using setBernoulli_real_subset_finset p
      (Set.subset_univ (({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))
  have h2 := probReal_isInfLSaturatedLine_le r ρ A H 0 p
  have h3 : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      (⋃ c ∈ rowWin, {ξ₀ | (({(c, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀}) ≤
      ((2 * R + 1 : ℕ) : ℝ) * (p : ℝ) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ c ∈ rowWin, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | (({(c, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} = (p : ℝ) := fun c _ ↦ by
      simpa using setBernoulli_real_subset_finset p
        (Set.subset_univ (({(c, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hrc : #rowWin = 2 * R + 1 := by dsimp only [rowWin]; rw [Int.card_Icc]; omega
    rw [hrc]
  have hm := measureReal_mono (μ := setBer((Set.univ : Set (ℤ × ℤ)), p)) hsub (measure_ne_top _ _)
  have hu1 := measureReal_union_le (μ := setBer((Set.univ : Set (ℤ × ℤ)), p))
    ({ξ₀ | (({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∪
      {ξ₀ | IsInfLSaturatedLine r ρ A H ξ₀ 0})
    (⋃ c ∈ rowWin, {ξ₀ | (({(c, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀})
  have hu2 := measureReal_union_le (μ := setBer((Set.univ : Set (ℤ × ℤ)), p))
    {ξ₀ | (({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀}
    {ξ₀ | IsInfLSaturatedLine r ρ A H ξ₀ 0}
  linarith

/-- **`\label{lemma-L-inf-lb6}` (`StochGe` form)**: For `1 ≤ s₁`, `1 ≤ s₂ < r`, and `1 ≤ ρ`,
the hitting time of the origin for `infiniteLZeroSet r s₁ s₂` satisfies
$T \gtrsim p^{-\gamma}$ where $\gamma = \frac{r s_1 + s_2}{1 + s_1}$ (`infiniteLGamma r s₁ s₂`).
Note that no upper bound on `s₁` is required for the lower bound. -/
theorem stochGe_crossOriginHitTime_infiniteLZeroSet {r s₁ s₂ ρ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) (hρ : 1 ≤ ρ) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-infiniteLGamma r s₁ s₂)) := by
  have hr : 1 ≤ r := by omega
  let γ := infiniteLGamma r s₁ s₂
  have hγ_pos : 0 < γ := infiniteLGamma_pos hs₂
  have hγ_sub_pos : 0 < γ - (s₂ : ℝ) := infiniteLGamma_sub_s2_pos hs₁ hs₂r
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-γ) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  rw [stochGe_iff_tendsto_prob_le ha_pos]
  intro t ht_nn ht_o
  let η : ℝ := (γ - (s₂ : ℝ)) / 2
  have hη_pos : 0 < η := half_pos hγ_sub_pos
  have hγη_pos : 0 < γ - η := by
    have : (0 : ℝ) < (s₂ : ℝ) := by exact_mod_cast hs₂
    dsimp only [η]; linarith
  let R := infLBlueRad r ρ
  have hR_pos : 1 ≤ R := by dsimp only [R]; rw [infLBlueRad_def]; nlinarith
  let D : ℕ := Nat.ceil (2 * (infLPathConst r s₂ ρ : ℝ) * Real.exp 1 * (ρ : ℝ)) + 1
  have hD_ge : 2 * (infLPathConst r s₂ ρ : ℝ) * Real.exp 1 * (ρ : ℝ) ≤ (D : ℝ) := by
    have := Nat.le_ceil (2 * (infLPathConst r s₂ ρ : ℝ) * Real.exp 1 * (ρ : ℝ))
    dsimp only [D]; push_cast; linarith
  have hD_ge_rho : ρ + 1 ≤ D := by
    have hC4 : 1 ≤ infLPathConst r s₂ ρ := by
      dsimp only [infLPathConst]
      have h1 : 1 ≤ (10 * infLBlueRad r ρ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ (4 * infLBlueRad r ρ + 1) ^ (2 * s₂) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hle : (ρ : ℝ) ≤ 2 * (infLPathConst r s₂ ρ : ℝ) * Real.exp 1 * (ρ : ℝ) := by
      have hC1 : (1 : ℝ) ≤ (infLPathConst r s₂ ρ : ℝ) := by exact_mod_cast hC4
      have hCe : (1 : ℝ) ≤ (infLPathConst r s₂ ρ : ℝ) * Real.exp 1 :=
        one_le_mul_of_one_le_of_one_le hC1 he1
      nlinarith [show (0 : ℝ) ≤ (ρ : ℝ) by positivity]
    have hceil : ρ ≤ Nat.ceil (2 * (infLPathConst r s₂ ρ : ℝ) * Real.exp 1 * (ρ : ℝ)) := by
      exact_mod_cast hle.trans (Nat.le_ceil _)
    dsimp only [D]; omega
  let Keps : ℕ := 10 * D * R + 1
  have hKeps_ge_rho : ρ + 2 ≤ Keps := by dsimp only [Keps]; nlinarith
  let tTilde : unitInterval → ℝ := fun p ↦ max (t p) ((p : ℝ) ^ (-(γ - η)))
  let tN : unitInterval → ℕ := fun p ↦ Nat.floor (tTilde p)
  let A : unitInterval → ℕ := fun p ↦
    Nat.ceil ((Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂) + 5 * R
  let H : unitInterval → ℕ := fun p ↦ Nat.floor ((A p : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)))
  let J₀ : unitInterval → ℕ := fun p ↦ A p / (5 * R) + 1
  have htTilde_o : Tendsto (fun p ↦ tTilde p * (p : ℝ) ^ γ) smallProbFilter (nhds 0) := by
    have ht_zero : Tendsto (fun p ↦ t p * (p : ℝ) ^ γ) smallProbFilter (nhds 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [eventually_pos_smallProbFilter, ht_nn, ht_o.bound (half_pos hε)] with
        p hp hpt hb
      rw [Real.norm_of_nonneg hpt, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le] at hb
      rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg hpt (Real.rpow_pos_of_pos hp _).le)]
      have hmul := mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos hp γ).le
      have hcancel : (p : ℝ) ^ (-γ) * (p : ℝ) ^ γ = 1 := by
        rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
      have hle : t p * (p : ℝ) ^ γ ≤ ε / 2 := by
        calc t p * (p : ℝ) ^ γ ≤ (ε / 2) * (p : ℝ) ^ (-γ) * (p : ℝ) ^ γ := hmul
          _ = ε / 2 := by rw [mul_assoc, hcancel, mul_one]
      linarith
    have hpow_zero : Tendsto (fun p : unitInterval ↦ (p : ℝ) ^ (-(γ - η)) * (p : ℝ) ^ γ)
        smallProbFilter (nhds 0) := by
      refine (tendsto_rpow_pos_zero_smallProbFilter hη_pos).congr' ?_
      filter_upwards [eventually_pos_smallProbFilter] with p hp
      rw [← Real.rpow_add hp]; congr 1; ring
    have hmax : Tendsto (fun p ↦ max (t p * (p : ℝ) ^ γ) ((p : ℝ) ^ (-(γ - η)) * (p : ℝ) ^ γ))
        smallProbFilter (nhds 0) := by
      simpa using ht_zero.max hpow_zero
    refine hmax.congr' ?_
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    exact (max_mul_of_nonneg _ _ (Real.rpow_pos_of_pos hp γ).le).symm
  have hA_small : Tendsto (fun p ↦ (A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ)))
      smallProbFilter (nhds 0) := by
    have hupper : Tendsto (fun p : unitInterval ↦
        (Keps : ℝ) * (tTilde p * (p : ℝ) ^ γ) +
          ((5 * R + 1 : ℕ) : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ)))
        smallProbFilter (nhds 0) := by
      simpa using (htTilde_o.const_mul (Keps : ℝ)).add
        ((tendsto_rpow_pos_zero_smallProbFilter hγ_sub_pos).const_mul ((5 * R + 1 : ℕ) : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun p ↦ by have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1; positivity) ?_
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    have htT_nn : 0 ≤ tTilde p :=
      le_trans (Real.rpow_pos_of_pos hp _).le (le_max_right _ _)
    have hAle : (A p : ℝ) ≤ (Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂ + ((5 * R + 1 : ℕ) : ℝ) := by
      have hceil : (Nat.ceil ((Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂) : ℝ) ≤
          (Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂ + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      dsimp only [A]; push_cast; linarith
    have hexp : (p : ℝ) ^ s₂ * (p : ℝ) ^ (γ - (s₂ : ℝ)) = (p : ℝ) ^ γ := by
      rw [← Real.rpow_natCast (p : ℝ) s₂, ← Real.rpow_add hp]; congr 1; ring
    calc (A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ))
        ≤ ((Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂ + ((5 * R + 1 : ℕ) : ℝ)) *
            (p : ℝ) ^ (γ - (s₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right hAle (Real.rpow_pos_of_pos hp _).le
      _ = (Keps : ℝ) * (tTilde p * ((p : ℝ) ^ s₂ * (p : ℝ) ^ (γ - (s₂ : ℝ)))) +
            ((5 * R + 1 : ℕ) : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ)) := by ring
      _ = _ := by rw [hexp]
  have hA1 : ∀ᶠ p in smallProbFilter, 1 ≤ A p := Eventually.of_forall fun p ↦ by
    dsimp only [A]; omega
  have hH_le : ∀ᶠ p in smallProbFilter, (H p : ℝ) ≤ (A p : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)) := by
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    exact Nat.floor_le (by positivity)
  have hcompl_zero := tendsto_probReal_compl_infL_inert hs₁ hs₂ hs₂r hρ hA1 hH_le hA_small
  have hcol_zero : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
        (0, 0) ∈ infLColoredSet r s₁ s₂ ρ (A p) (H p) ξ₀})
      smallProbFilter (nhds 0) := by
    have hp_zero : Tendsto (fun p : unitInterval ↦ (p : ℝ)) smallProbFilter (nhds 0) :=
      tendsto_coe_smallProbFilter.mono_right nhdsWithin_le_nhds
    have hrγ_pos : 0 < (r : ℝ) - γ := sub_pos.mpr (infiniteLGamma_lt_r (s₁ := s₁) hs₂r)
    have hupper : Tendsto (fun p : unitInterval ↦
        ((2 * R + 2 : ℕ) : ℝ) * (p : ℝ) +
          3 * (infLSatConst r ρ : ℝ) *
            ((A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ))) * (p : ℝ) ^ ((r : ℝ) - γ))
        smallProbFilter (nhds 0) := by
      have h1 : Tendsto (fun p : unitInterval ↦ ((2 * R + 2 : ℕ) : ℝ) * (p : ℝ))
          smallProbFilter (nhds 0) := by simpa using hp_zero.const_mul ((2 * R + 2 : ℕ) : ℝ)
      have h2 : Tendsto (fun p : unitInterval ↦
          3 * (infLSatConst r ρ : ℝ) *
            ((A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ))) * (p : ℝ) ^ ((r : ℝ) - γ))
          smallProbFilter (nhds 0) := by
        simpa [mul_assoc] using ((hA_small.const_mul (3 * (infLSatConst r ρ : ℝ))).mul
          (tendsto_rpow_pos_zero_smallProbFilter hrγ_pos))
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_pos_smallProbFilter, hA1, hH_le] with p hp hA1p hHp
    have h0 := probReal_origin_colored_le (s₁ := s₁) (A := A p) (H := H p) hs₂ hr hρ p
    have hA_ge1 : (1 : ℝ) ≤ (A p : ℝ) := by exact_mod_cast hA1p
    have hp_s2_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (-(s₂ : ℝ)) := by
      rw [Real.rpow_neg hp.le, Real.rpow_natCast]
      exact (one_le_inv₀ (pow_pos hp s₂)).mpr (pow_le_one₀ hp.le (unitInterval.le_one p))
    have hH2 : ((2 * H p + 1 : ℕ) : ℝ) ≤ 3 * (A p : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)) := by
      push_cast; nlinarith
    have hexp : (p : ℝ) ^ (-(s₂ : ℝ)) * (p : ℝ) ^ r =
        (p : ℝ) ^ (γ - (s₂ : ℝ)) * (p : ℝ) ^ ((r : ℝ) - γ) := by
      rw [← Real.rpow_natCast (p : ℝ) r, ← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; ring
    have hsat_le : (infLSatConst r ρ : ℝ) * ((2 * H p + 1 : ℕ) : ℝ) * (p : ℝ) ^ r ≤
        3 * (infLSatConst r ρ : ℝ) *
          ((A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ))) * (p : ℝ) ^ ((r : ℝ) - γ) := by
      calc (infLSatConst r ρ : ℝ) * ((2 * H p + 1 : ℕ) : ℝ) * (p : ℝ) ^ r
          ≤ (infLSatConst r ρ : ℝ) * (3 * (A p : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ))) * (p : ℝ) ^ r := by
            gcongr
        _ = 3 * (infLSatConst r ρ : ℝ) * (A p : ℝ) * ((p : ℝ) ^ (-(s₂ : ℝ)) * (p : ℝ) ^ r) := by
            ring
        _ = 3 * (infLSatConst r ρ : ℝ) *
              ((A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ))) * (p : ℝ) ^ ((r : ℝ) - γ) := by
            rw [hexp]; ring
    dsimp only [R] at *; push_cast at *; linarith
  have htTilde_le : ∀ᶠ p in smallProbFilter, tTilde p ≤ (p : ℝ) ^ (-γ) := by
    have hle1 : ∀ᶠ p in smallProbFilter, tTilde p * (p : ℝ) ^ γ < 1 :=
      htTilde_o.eventually (Iio_mem_nhds one_pos)
    filter_upwards [eventually_pos_smallProbFilter, hle1] with p hp hlt
    have hcancel : (p : ℝ) ^ γ * (p : ℝ) ^ (-γ) = 1 := by
      rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
    calc tTilde p = (tTilde p * (p : ℝ) ^ γ) * (p : ℝ) ^ (-γ) := by rw [mul_assoc, hcancel, mul_one]
      _ ≤ 1 * (p : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right hlt.le (Real.rpow_pos_of_pos hp _).le
      _ = (p : ℝ) ^ (-γ) := one_mul _
  have hA_ge_u : ∀ᶠ p : unitInterval in smallProbFilter, (p : ℝ) ^ (-η) ≤ (A p : ℝ) := by
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    have hK1 : (1 : ℝ) ≤ (Keps : ℝ) := by dsimp only [Keps]; norm_cast; omega
    have hprod : (p : ℝ) ^ (-(γ - η)) * (p : ℝ) ^ s₂ = (p : ℝ) ^ (-η) := by
      rw [← Real.rpow_natCast (p : ℝ) s₂, ← Real.rpow_add hp]; congr 1; dsimp only [η]; ring
    have h1 : (p : ℝ) ^ (-η) ≤ (Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂ := by
      calc (p : ℝ) ^ (-η) = 1 * (p : ℝ) ^ (-(γ - η)) * (p : ℝ) ^ s₂ := by rw [one_mul, hprod]
        _ ≤ (Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂ := by
          have hp_pos := Real.rpow_pos_of_pos hp (-(γ - η))
          have hps_nn : (0 : ℝ) ≤ (p : ℝ) ^ s₂ := pow_nonneg hp.le s₂
          have hle_max : (p : ℝ) ^ (-(γ - η)) ≤ tTilde p := le_max_right _ _
          have h12 : 1 * (p : ℝ) ^ (-(γ - η)) ≤ (Keps : ℝ) * tTilde p :=
            mul_le_mul hK1 hle_max hp_pos.le (by positivity)
          exact mul_le_mul_of_nonneg_right h12 hps_nn
    have h2 : (Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂ ≤ (A p : ℝ) := by
      have hceil := Nat.le_ceil ((Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂)
      dsimp only [A]; push_cast; linarith
    exact h1.trans h2
  have hJ₀_ge : ∀ᶠ p in smallProbFilter, (D : ℝ) * (tN p : ℝ) * (p : ℝ) ^ s₂ ≤ (J₀ p : ℝ) := by
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    have htT_nn : 0 ≤ tTilde p := le_trans (Real.rpow_pos_of_pos hp _).le (le_max_right _ _)
    have htN_le : (tN p : ℝ) ≤ tTilde p := Nat.floor_le htT_nn
    have hdiv : A p ≤ 5 * R * J₀ p := by
      dsimp only [J₀]; exact (Nat.lt_mul_div_succ (A p) (by omega : 0 < 5 * R)).le
    have hdivR : (A p : ℝ) ≤ (5 * (R : ℝ)) * (J₀ p : ℝ) := by exact_mod_cast hdiv
    have hA_lb : (10 * (D : ℝ) * (R : ℝ)) * (tN p : ℝ) * (p : ℝ) ^ s₂ ≤ (A p : ℝ) := by
      have hKeps_lb : (10 * (D : ℝ) * (R : ℝ)) ≤ (Keps : ℝ) := by
        dsimp only [Keps]; push_cast; linarith
      have h1 : (10 * (D : ℝ) * (R : ℝ)) * (tN p : ℝ) * (p : ℝ) ^ s₂ ≤
          (Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂ := by
        have hps_nn : (0 : ℝ) ≤ (p : ℝ) ^ s₂ := pow_nonneg hp.le s₂
        have h12 : (10 * (D : ℝ) * (R : ℝ)) * (tN p : ℝ) ≤ (Keps : ℝ) * tTilde p :=
          mul_le_mul hKeps_lb htN_le (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right h12 hps_nn
      have h2 : (Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂ ≤ (A p : ℝ) := by
        have hceil := Nat.le_ceil ((Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂)
        dsimp only [A]; push_cast; linarith
      exact h1.trans h2
    have h5R_pos : (0 : ℝ) < 5 * (R : ℝ) := by positivity
    nlinarith [show (0 : ℝ) ≤ (D : ℝ) * (tN p : ℝ) * (p : ℝ) ^ s₂ by positivity]
  have hH_gt : ∀ᶠ p in smallProbFilter, ((ρ * tN p : ℕ) : ℤ) < (H p : ℤ) := by
    have htT_ge1 : ∀ᶠ p : unitInterval in smallProbFilter, (1 : ℝ) ≤ (p : ℝ) ^ (-(γ - η)) :=
      (tendsto_rpow_neg_atTop_smallProbFilter hγη_pos).eventually (Ici_mem_atTop 1)
    filter_upwards [eventually_pos_smallProbFilter, htT_ge1] with p hp hge1
    have htT_ge : 1 ≤ tTilde p := hge1.trans (le_max_right _ _)
    have htN_le : (tN p : ℝ) ≤ tTilde p := Nat.floor_le (by linarith)
    have hps_cancel : (p : ℝ) ^ s₂ * (p : ℝ) ^ (-(s₂ : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (p : ℝ) s₂, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
    have hA_lb : (Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂ ≤ (A p : ℝ) := by
      have hceil := Nat.le_ceil ((Keps : ℝ) * tTilde p * (p : ℝ) ^ s₂)
      dsimp only [A]; push_cast; linarith
    have hH_lb : (Keps : ℝ) * tTilde p < (H p : ℝ) + 1 := by
      have hfl : (A p : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)) < (H p : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hmul := mul_le_mul_of_nonneg_right hA_lb (Real.rpow_pos_of_pos hp (-(s₂ : ℝ))).le
      rw [mul_assoc, hps_cancel, mul_one] at hmul
      exact lt_of_le_of_lt hmul hfl
    have hK_real : ((ρ : ℝ) + 2) ≤ (Keps : ℝ) := by exact_mod_cast hKeps_ge_rho
    have hstrict : ((ρ * tN p : ℕ) : ℝ) < (H p : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hstrict
  have hpath_zero : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      (⋃ s ∈ Finset.range (ρ * tN p + 1), ⋃ j ∈ Finset.Icc (J₀ p) s,
        existsLB5PathEvent r s₂ ρ (A p) (H p) (0, 0) s j))
      smallProbFilter (nhds 0) := by
    let k : ℕ := Nat.ceil (γ / η) + 1
    let c : ℝ := Real.log 2 / (5 * (R : ℝ))
    have hc_pos : 0 < c := div_pos (Real.log_pos (by norm_num)) (by positivity)
    have hu_atTop : Tendsto (fun p : unitInterval ↦ (p : ℝ) ^ (-η)) smallProbFilter atTop :=
      tendsto_rpow_neg_atTop_smallProbFilter hη_pos
    have hcu_atTop : Tendsto (fun p : unitInterval ↦ c * (p : ℝ) ^ (-η)) smallProbFilter atTop :=
      hu_atTop.const_mul_atTop hc_pos
    have hpow_exp : Tendsto (fun p : unitInterval ↦
        ((2 * ρ + 2 : ℕ) : ℝ) / c ^ k *
          ((c * (p : ℝ) ^ (-η)) ^ k * Real.exp (-(c * (p : ℝ) ^ (-η)))))
        smallProbFilter (nhds 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hcu_atTop
      simpa [Function.comp_def] using h0.const_mul (((2 * ρ + 2 : ℕ) : ℝ) / c ^ k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_exp
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_pos_smallProbFilter, htTilde_le, hA_ge_u, hJ₀_ge,
      hu_atTop.eventually (Ici_mem_atTop 1)] with p hp htLe hAu hJge hu1
    have htail := probReal_existsLB5Path_tail_le (r := r) (s₂ := s₂) (ρ := ρ) (A := A p) (H := H p)
      (0, 0) hD_ge (by dsimp only [J₀]; exact Nat.succ_le_succ (Nat.zero_le _)) p hJge
    have htT_nn : 0 ≤ tTilde p := le_trans (Real.rpow_pos_of_pos hp _).le (le_max_right _ _)
    have htN_le : (tN p : ℝ) ≤ (p : ℝ) ^ (-γ) := (Nat.floor_le htT_nn).trans htLe
    have hγ_le_kη : γ ≤ (k : ℝ) * η := by
      have hceil : γ / η ≤ (k : ℝ) := by
        have := Nat.le_ceil (γ / η); dsimp only [k]; push_cast; linarith
      exact (div_le_iff₀ hη_pos).mp hceil
    have hpγ_le : (p : ℝ) ^ (-γ) ≤ ((p : ℝ) ^ (-η)) ^ k := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-η)) k, ← Real.rpow_mul hp.le]
      exact Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by linarith)
    have hpref : 2 * ((ρ * tN p + 1 : ℕ) : ℝ) ≤ ((2 * ρ + 2 : ℕ) : ℝ) * ((p : ℝ) ^ (-η)) ^ k := by
      have huk1 : (1 : ℝ) ≤ ((p : ℝ) ^ (-η)) ^ k := one_le_pow₀ hu1
      push_cast; nlinarith [htN_le.trans hpγ_le]
    have hhalf_le : (1 / 2 : ℝ) ^ (J₀ p) ≤ Real.exp (-(c * (p : ℝ) ^ (-η))) := by
      have hdiv : A p ≤ 5 * R * J₀ p := by
        dsimp only [J₀]; exact (Nat.lt_mul_div_succ (A p) (by omega : 0 < 5 * R)).le
      have hJ_lb : (p : ℝ) ^ (-η) / (5 * (R : ℝ)) ≤ (J₀ p : ℝ) := by
        have hdivR : (A p : ℝ) ≤ (5 * (R : ℝ)) * (J₀ p : ℝ) := by exact_mod_cast hdiv
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * (R : ℝ))]
        linarith
      have hexp_eq : (1 / 2 : ℝ) ^ (J₀ p) = Real.exp (-((J₀ p : ℝ) * Real.log 2)) := by
        rw [one_div, inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [hexp_eq]
      apply Real.exp_le_exp.mpr
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc_eq : c * (p : ℝ) ^ (-η) = ((p : ℝ) ^ (-η) / (5 * (R : ℝ))) * Real.log 2 := by
        dsimp only [c]; ring
      rw [hc_eq]; nlinarith
    have hmul_eq : ((2 * ρ + 2 : ℕ) : ℝ) * ((p : ℝ) ^ (-η)) ^ k *
        Real.exp (-(c * (p : ℝ) ^ (-η))) =
        ((2 * ρ + 2 : ℕ) : ℝ) / c ^ k *
          ((c * (p : ℝ) ^ (-η)) ^ k * Real.exp (-(c * (p : ℝ) ^ (-η)))) := by
      rw [mul_pow]; field_simp
    calc (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          (⋃ s ∈ Finset.range (ρ * tN p + 1), ⋃ j ∈ Finset.Icc (J₀ p) s,
            existsLB5PathEvent r s₂ ρ (A p) (H p) (0, 0) s j)
        ≤ 2 * ((ρ * tN p + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (J₀ p) := htail
      _ ≤ ((2 * ρ + 2 : ℕ) : ℝ) * ((p : ℝ) ^ (-η)) ^ k * Real.exp (-(c * (p : ℝ) ^ (-η))) :=
          mul_le_mul hpref hhalf_le (by positivity) (by positivity)
      _ = _ := hmul_eq
  have hsum_zero : Tendsto (fun p ↦
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
          IsInfLInertOnBox r s₁ s₂ ρ (A p) (H p) ξ₀}ᶜ +
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
          (0, 0) ∈ infLColoredSet r s₁ s₂ ρ (A p) (H p) ξ₀} +
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        (⋃ s ∈ Finset.range (ρ * tN p + 1), ⋃ j ∈ Finset.Icc (J₀ p) s,
          existsLB5PathEvent r s₂ ρ (A p) (H p) (0, 0) s j))
      smallProbFilter (nhds 0) := by
    simpa using (hcompl_zero.add hcol_zero).add hpath_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter, ht_nn, hH_gt] with p hp htp hHgt
  have htT_nn : 0 ≤ tTilde p := le_trans (Real.rpow_pos_of_pos hp _).le (le_max_right _ _)
  have hsub : {ξ₀ : Set (ℤ × ℤ) | ennrealLeReal
      (crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ : ℝ≥0∞) (t p)} ⊆
      ({ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
          IsInfLInertOnBox r s₁ s₂ ρ (A p) (H p) ξ₀}ᶜ ∪
       {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
          (0, 0) ∈ infLColoredSet r s₁ s₂ ρ (A p) (H p) ξ₀}) ∪
      (⋃ s ∈ Finset.range (ρ * tN p + 1), ⋃ j ∈ Finset.Icc (J₀ p) s,
        existsLB5PathEvent r s₂ ρ (A p) (H p) (0, 0) s j) := by
    intro ξ₀ hξ
    by_cases hgood : InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
        IsInfLInertOnBox r s₁ s₂ ρ (A p) (H p) ξ₀
    · rcases hgood with ⟨hE1, hE2, hinert⟩
      by_cases hcol : (0, 0) ∈ infLColoredSet r s₁ s₂ ρ (A p) (H p) ξ₀
      · exact Or.inl (Or.inr ⟨hE1, hE2, hcol⟩)
      · right
        have hle_tN : crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ ≤ (tN p : ℕ∞) := by
          have h2 : (crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ : ℝ≥0∞) ≤
              ENNReal.ofReal (tTilde p) :=
            ((ennrealLeReal_of_nonneg htp).mp hξ).trans
              (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          cases hT : crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ using ENat.recTopCoe with
          | top =>
            rw [hT, ENat.toENNReal_top] at h2
            exact absurd (top_le_iff.mp h2) ENNReal.ofReal_ne_top
          | coe k =>
            rw [hT, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
              ENNReal.ofReal_le_ofReal_iff htT_nn] at h2
            exact Nat.cast_le.mpr (Nat.le_floor h2)
        have hmem_G : (0, 0) ∈ infLGreenGrowth r s₁ s₂ ρ (A p) (H p) ξ₀ (tN p) :=
          crossGrowth_subset_infLGreenGrowth r s₁ s₂ ρ (A p) (H p) ξ₀ (tN p)
            (crossOriginHitTime_le_coe_iff.mp hle_tN)
        obtain ⟨xs, h4⟩ := infL_lb4 hs₂ hr hρ hE1 hE2 hinert (tN p) (0, 0) hmem_G hcol
        have hdy := infL_lb4_vert_diff_le h4
        have hy0_le : |(xs 0).2| ≤ (H p : ℤ) := by
          simp only [zero_sub, abs_neg] at hdy
          have : ((tN p * ρ : ℕ) : ℤ) = ((ρ * tN p : ℕ) : ℤ) := by
            exact_mod_cast Nat.mul_comm (tN p) ρ
          omega
        have hx0_gt : (A p : ℤ) < |(xs 0).1| := by
          by_contra hle; push Not at hle
          exact ((isInfLLB4Path_def ..).mp h4).1 (mem_infLBox.mpr ⟨hle, hy0_le⟩)
        obtain ⟨s, hs_le, ys, isLat, W, hy0_eq, h5⟩ := infL_lb5 hs₂ hr hρ h4
        let j := #(Finset.univ.filter (fun i : Fin s ↦ isLat i = true))
        have hdx := infL_lb5_horiz_diff_le h5
        simp only [zero_sub, abs_neg, hy0_eq] at hdx
        have hj_ge : J₀ p ≤ j := by
          have hlt_nat : A p < j * (5 * R) := by
            have : (A p : ℤ) < ((j * (5 * R) : ℕ) : ℤ) := lt_of_lt_of_le hx0_gt hdx
            exact_mod_cast this
          dsimp only [J₀]
          have hdiv : A p / (5 * R) < j := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt_nat
          omega
        have hj_le_s : j ≤ s :=
          (Finset.card_filter_le _ _).trans (by simp)
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨s, Finset.mem_range.mpr (by omega), j, Finset.mem_Icc.mpr ⟨hj_ge, hj_le_s⟩,
          ys, isLat, W, h5, rfl⟩
    · exact Or.inl (Or.inl hgood)
  have hm := measureReal_mono (μ := setBer((Set.univ : Set (ℤ × ℤ)), p)) hsub (measure_ne_top _ _)
  have hu1 := measureReal_union_le (μ := setBer((Set.univ : Set (ℤ × ℤ)), p))
    ({ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
        IsInfLInertOnBox r s₁ s₂ ρ (A p) (H p) ξ₀}ᶜ ∪
     {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
        (0, 0) ∈ infLColoredSet r s₁ s₂ ρ (A p) (H p) ξ₀})
    (⋃ s ∈ Finset.range (ρ * tN p + 1), ⋃ j ∈ Finset.Icc (J₀ p) s,
      existsLB5PathEvent r s₂ ρ (A p) (H p) (0, 0) s j)
  have hu2 := measureReal_union_le (μ := setBer((Set.univ : Set (ℤ × ℤ)), p))
    {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
      IsInfLInertOnBox r s₁ s₂ ρ (A p) (H p) ξ₀}ᶜ
    {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
      (0, 0) ∈ infLColoredSet r s₁ s₂ ρ (A p) (H p) ξ₀}
  linarith

/-- **`\label{lemma-L-inf-lb6}` (`IsLowerPower` form)**: For `1 ≤ s₁`, `1 ≤ s₂ < r`, and `1 ≤ ρ`,
`infiniteLGamma r s₁ s₂` is a lower power for `infiniteLZeroSet r s₁ s₂`. -/
theorem isLowerPower_infiniteLZeroSet {r s₁ s₂ ρ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) (hρ : 1 ≤ ρ) :
    IsLowerPower (infiniteLZeroSet r s₁ s₂) ρ (infiniteLGamma r s₁ s₂) := by
  rw [isLowerPower_def]
  refine ⟨infiniteLGamma_pos hs₂, fun ε hε ↦ ?_⟩
  refine (stochGe_crossOriginHitTime_infiniteLZeroSet hs₁ hs₂ hs₂r hρ).mono_scale ?_
  filter_upwards [eventually_pos_smallProbFilter] with p hp
  exact Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by linarith)

end PathCountingAndLB6

/-! ### 2. Main theorem `\label{thm-L-infinite}` -/

section MainTheorem

/-- Tight hitting-time scaling $T \asymp p^{-\gamma}$ for the infinite L-shaped zero-set
`infiniteLZeroSet r s₁ s₂` with $1 \le s_1 \le \rho$ and $1 \le s_2 < r \le \rho$. -/
theorem stochAsymp_crossOriginHitTime_infiniteLZeroSet {r s₁ s₂ ρ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) (hρ : r ≤ ρ) (hs₁ρ : s₁ ≤ ρ) :
    StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-infiniteLGamma r s₁ s₂)) := by
  rw [stochAsymp_def]
  exact ⟨stochLe_crossOriginHitTime_infiniteLZeroSet hs₁ hs₂ hs₂r hρ hs₁ρ,
    stochGe_crossOriginHitTime_infiniteLZeroSet hs₁ hs₂ hs₂r (by omega)⟩

/-- **`\label{thm-L-infinite}`**: For the infinite L-shaped zero-set with minimal counts `(0, r)`
and `(s₁, s₂)` satisfying `1 ≤ s₁ ≤ ρ` and `1 ≤ s₂ < r ≤ ρ`, the pure critical power is
$\gamma = \frac{r s_1 + s_2}{1 + s_1}$ (`infiniteLGamma r s₁ s₂`). -/
theorem thm_L_infinite {r s₁ s₂ ρ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) (hρ : r ≤ ρ) (hs₁ρ : s₁ ≤ ρ) :
    IsPureCriticalPower (infiniteLZeroSet r s₁ s₂) ρ (infiniteLGamma r s₁ s₂) :=
  isPureCriticalPower_of_stochAsymp (infiniteLGamma_pos hs₂)
    (stochAsymp_crossOriginHitTime_infiniteLZeroSet hs₁ hs₂ hs₂r hρ hs₁ρ)

/-- **`\label{thm-L-infinite}` (supercritical-range form)**: restated directly in terms of
`IsSupercriticalCrossRange (infiniteLZeroSet r s₁ s₂) ρ` together with `s₁ ≤ ρ`. -/
theorem thm_L_infinite_of_isSupercriticalCrossRange {r s₁ s₂ ρ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r)
    (hρ : IsSupercriticalCrossRange (infiniteLZeroSet r s₁ s₂) ρ) (hs₁ρ : s₁ ≤ ρ) :
    IsPureCriticalPower (infiniteLZeroSet r s₁ s₂) ρ (infiniteLGamma r s₁ s₂) :=
  thm_L_infinite hs₁ hs₂ hs₂r
    ((isSupercriticalCrossRange_infiniteLZeroSet hs₁ hs₂).mp hρ) hs₁ρ

end MainTheorem

end Papers.arxiv_2305_04378
