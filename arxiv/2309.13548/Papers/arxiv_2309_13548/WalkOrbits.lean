module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Liu, Mengting Wang, Zixian Li,
   "Quantum All-Subkeys-Recovery Attacks on 6-round Feistel-2* Structure Based on
   Multi-Equations Quantum Claw Finding", arXiv:2309.13548, https://arxiv.org/abs/2309.13548,
   DOI: https://doi.org/10.1007/s11128-023-03877-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2309_13548.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orbit Decomposition of Ambainis's Quantum Walk

Symmetry-orbit reduction of Ambainis's quantum walk (`walkStep` from
`Papers.«arxiv-2309.13548».Defs`) relative to a marked element `j* ∈ J`.

## Main definitions

* `Papers.«arxiv-2309.13548».walkAngle`: exact eigenangle
  `θ(m, r) = 2 arcsin √(m / ((r + 1)(m - r)))` of `walkStep` on the 3D invariant subspace.
* `Papers.«arxiv-2309.13548».orbitSet0`, `orbitSet1`, `orbitSet2`, `orbitVec0`, `orbitVec1`,
  `orbitVec2`: the three symmetry-orbit subsets and orthonormal basis states of `WalkVertex J r`.
* `Papers.«arxiv-2309.13548».walkDiff2Conj`: the conjugated step-3 diffusion
  `walkRemove ∘ walkDiff2 ∘ walkInsert`.

## Main results

* `Papers.«arxiv-2309.13548».walkAngle_half_sin`, `walkAngle_half_cos`, `cos_walkAngle`,
  `sin_walkAngle`, `walkAngle_ge_two_div_sqrt`: exact trigonometric identities and lower bound
  for `walkAngle`.
* `Papers.«arxiv-2309.13548».walkUniform_eq_orbit`: expansion of `walkUniform` in
  `{orbitVec0, orbitVec1, orbitVec2}`.
* `Papers.«arxiv-2309.13548».walkDiff1_orbitVec0`, `walkDiff1_orbitVec1`, `walkDiff1_orbitVec2`,
  `walkDiff2Conj_orbitVec0`, `walkDiff2Conj_orbitVec1`, `walkDiff2Conj_orbitVec2`: explicit
  `3 × 3` matrix action of both reflections on the orbit basis.
-/

public section

namespace Papers.arxiv_2309_13548

open Finset Real

section WalkOrbits

variable {α : Type*} [DecidableEq α]

/-- Exact eigenangle `θ(m, r) = 2 arcsin √(m / ((r + 1)(m - r)))` of Ambainis's walk on
`r`-subsets of an `m`-element set. -/
noncomputable def walkAngle (m r : ℕ) : ℝ :=
  2 * Real.arcsin (Real.sqrt ((m : ℝ) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ))))

theorem walkAngle_half_sin {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ m) :
    Real.sin (walkAngle m r / 2) =
      Real.sqrt ((m : ℝ) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ))) := by
  have hden : (0 : ℝ) < (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) := by
    have : 0 < m - r := by omega
    positivity
  have hle : (m : ℝ) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one hden]
    have hnat : m ≤ (r + 1) * (m - r) := by
      have h1' : r * (m - r - 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
      have h2 : (r + 1) * (m - r) = m + r * (m - r - 1) := by
        zify [show r ≤ m by omega, show 1 ≤ m - r by omega]
        ring
      omega
    exact_mod_cast hnat
  have hhalf : walkAngle m r / 2 =
      Real.arcsin (Real.sqrt ((m : ℝ) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)))) := by
    simp [walkAngle]
  rw [hhalf, Real.sin_arcsin]
  · linarith [Real.sqrt_nonneg ((m : ℝ) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)))]
  · exact Real.sqrt_le_one.mpr hle

theorem walkAngle_half_cos {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ m) :
    Real.cos (walkAngle m r / 2) =
      Real.sqrt (((r : ℝ) * ((m - r - 1 : ℕ) : ℝ)) /
        (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ))) := by
  have hhalf : walkAngle m r / 2 =
      Real.arcsin (Real.sqrt ((m : ℝ) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)))) := by
    simp [walkAngle]
  have hsub : 1 - (m : ℝ) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) =
      ((r : ℝ) * ((m - r - 1 : ℕ) : ℝ)) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) := by
    have hcast : ((m - r - 1 : ℕ) : ℝ) = (m : ℝ) - r - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have hcast2 : ((m - r : ℕ) : ℝ) = (m : ℝ) - r := Nat.cast_sub (by omega)
    have hmr_ne : (m : ℝ) - r ≠ 0 := by
      rw [← hcast2]; exact_mod_cast (by omega : m - r ≠ 0)
    have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [hcast, hcast2]
    push_cast
    field_simp [hmr_ne, hr1_ne]
    ring
  rw [hhalf, Real.cos_arcsin, Real.sq_sqrt (by positivity), hsub]

theorem cos_walkAngle {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ m) :
    Real.cos (walkAngle m r) =
      1 - 2 * (m : ℝ) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) := by
  have h2 : walkAngle m r = 2 * (walkAngle m r / 2) := by ring
  rw [h2, Real.cos_two_mul', walkAngle_half_sin hr1 hrm, walkAngle_half_cos hr1 hrm,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hcast : ((m - r - 1 : ℕ) : ℝ) = (m : ℝ) - r - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hcast2 : ((m - r : ℕ) : ℝ) = (m : ℝ) - r := Nat.cast_sub (by omega)
  have hmr_ne : (m : ℝ) - r ≠ 0 := by
    rw [← hcast2]; exact_mod_cast (by omega : m - r ≠ 0)
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [hcast, hcast2]
  push_cast
  field_simp [hmr_ne, hr1_ne]
  ring

theorem sin_walkAngle {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ m) :
    Real.sin (walkAngle m r) =
      2 * Real.sqrt ((m : ℝ) * r * ((m - r - 1 : ℕ) : ℝ)) /
        (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) := by
  have h2 : walkAngle m r = 2 * (walkAngle m r / 2) := by ring
  rw [h2, Real.sin_two_mul, walkAngle_half_sin hr1 hrm, walkAngle_half_cos hr1 hrm]
  have hden_pos : (0 : ℝ) < (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) := by
    have : 0 < m - r := by omega
    positivity
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
  have hsq : Real.sqrt (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) *
      Real.sqrt (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) =
      (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) :=
    Real.mul_self_sqrt hden_pos.le
  have hmul : (m : ℝ) * ((r : ℝ) * ((m - r - 1 : ℕ) : ℝ)) =
      (m : ℝ) * r * ((m - r - 1 : ℕ) : ℝ) := by ring
  calc
    2 * (Real.sqrt (m : ℝ) / Real.sqrt (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ))) *
        (Real.sqrt ((r : ℝ) * ((m - r - 1 : ℕ) : ℝ)) /
          Real.sqrt (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)))
      = 2 * (Real.sqrt (m : ℝ) * Real.sqrt ((r : ℝ) * ((m - r - 1 : ℕ) : ℝ))) /
          (Real.sqrt (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) *
            Real.sqrt (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ))) := by ring
    _ = 2 * Real.sqrt ((m : ℝ) * r * ((m - r - 1 : ℕ) : ℝ)) /
          (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), hmul, hsq]

theorem walkAngle_pos {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ m) :
    0 < walkAngle m r := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hden : (0 : ℝ) < (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)) := by
    have : 0 < m - r := by omega
    positivity
  have hpos : 0 < Real.sqrt ((m : ℝ) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ))) :=
    Real.sqrt_pos.mpr (div_pos hm hden)
  have h := Real.arcsin_pos.mpr hpos
  simp only [walkAngle]
  linarith

theorem walkAngle_ge_two_div_sqrt {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ m) :
    2 / Real.sqrt ((r + 1 : ℕ) : ℝ) ≤ walkAngle m r := by
  have h1 : 1 / Real.sqrt ((r + 1 : ℕ) : ℝ) ≤
      Real.sqrt ((m : ℝ) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ))) := by
    rw [one_div, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    have hden1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hden2 : (0 : ℝ) < ((m - r : ℕ) : ℝ) := by
      have : 0 < m - r := by omega
      positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hden1 (mul_pos hden1 hden2)]
    have hmr : ((m - r : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m r
    nlinarith
  have hsin := walkAngle_half_sin hr1 hrm
  have hge : Real.sin (walkAngle m r / 2) ≤ walkAngle m r / 2 :=
    Real.sin_le (by linarith [walkAngle_pos hr1 hrm])
  have h2div : 2 / Real.sqrt ((r + 1 : ℕ) : ℝ) = 2 * (1 / Real.sqrt ((r + 1 : ℕ) : ℝ)) := by ring
  linarith

theorem walkAngle_le_pi_div_six {m r : ℕ} (hr : 32 ≤ r) (h2r : 2 * r ≤ m) :
    walkAngle m r ≤ Real.pi / 6 := by
  have hsin_le : Real.sqrt ((m : ℝ) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ))) ≤ 1 / 4 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hden : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ) := by
      have : 0 < m - r := by omega
      positivity
    rw [div_le_iff₀ hden]
    have hsub : ((m - r : ℕ) : ℝ) = (m : ℝ) - r := Nat.cast_sub (by omega)
    have hrR : (32 : ℝ) ≤ r := by exact_mod_cast hr
    have h2rR : 2 * (r : ℝ) ≤ m := by exact_mod_cast h2r
    rw [hsub]
    push_cast
    nlinarith
  have hquarter_le : (1 / 4 : ℝ) ≤ Real.sin (Real.pi / 12) := by
    have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
    have h2 : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
    have hcos2 : Real.cos (Real.pi / 6) = 1 - 2 * Real.sin (Real.pi / 12) ^ 2 := by
      rw [← h2, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 12)]
    have hsqrt3 : Real.sqrt 3 < 7 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsq : (1 / 4 : ℝ) ^ 2 ≤ Real.sin (Real.pi / 12) ^ 2 := by linarith
    have hnn : 0 ≤ Real.sin (Real.pi / 12) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    nlinarith
  have harc : Real.arcsin (Real.sqrt ((m : ℝ) / (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ)))) ≤
      Real.pi / 12 := by
    calc
      _ ≤ Real.arcsin (Real.sin (Real.pi / 12)) :=
          Real.arcsin_le_arcsin (le_trans hsin_le hquarter_le)
      _ = Real.pi / 12 :=
          Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simp only [walkAngle]
  linarith

/-- Orbit `A₀`: vertices `(S, i)` with `j* ∉ S` and `i ≠ j*`. -/
def orbitSet0 (J : Finset α) (r : ℕ) (jStar : α) : Finset (WalkVertex J r) :=
  univ.filter fun v ↦ jStar ∉ v.subset ∧ v.elem ≠ jStar

/-- Orbit `A₁`: vertices `(S, i)` with `j* ∉ S` and `i = j*`. -/
def orbitSet1 (J : Finset α) (r : ℕ) (jStar : α) : Finset (WalkVertex J r) :=
  univ.filter fun v ↦ jStar ∉ v.subset ∧ v.elem = jStar

/-- Orbit `A₂`: vertices `(S, i)` with `j* ∈ S`. -/
def orbitSet2 (J : Finset α) (r : ℕ) (jStar : α) : Finset (WalkVertex J r) :=
  univ.filter fun v ↦ jStar ∈ v.subset

theorem mem_orbitSet0 {J : Finset α} {r : ℕ} {jStar : α} {v : WalkVertex J r} :
    v ∈ orbitSet0 J r jStar ↔ jStar ∉ v.subset ∧ v.elem ≠ jStar := by
  simp [orbitSet0]

theorem mem_orbitSet1 {J : Finset α} {r : ℕ} {jStar : α} {v : WalkVertex J r} :
    v ∈ orbitSet1 J r jStar ↔ jStar ∉ v.subset ∧ v.elem = jStar := by
  simp [orbitSet1]

theorem mem_orbitSet2 {J : Finset α} {r : ℕ} {jStar : α} {v : WalkVertex J r} :
    v ∈ orbitSet2 J r jStar ↔ jStar ∈ v.subset := by
  simp [orbitSet2]

theorem card_orbitSet1 (J : Finset α) (r : ℕ) {jStar : α} (hj : jStar ∈ J) :
    (orbitSet1 J r jStar).card = (J.card - 1).choose r := by
  let emb : { s // s ∈ (J.erase jStar).powersetCard r } ↪ WalkVertex J r :=
    ⟨fun s ↦
      { subset := s.1
        elem := jStar
        subset_sub := (mem_powersetCard.mp s.2).1.trans (erase_subset _ _)
        card_eq := (mem_powersetCard.mp s.2).2
        elem_mem := mem_sdiff.mpr ⟨hj, fun h ↦
          (mem_erase.mp ((mem_powersetCard.mp s.2).1 h)).1 rfl⟩ },
      fun a b h ↦ Subtype.ext (congrArg WalkVertex.subset h)⟩
  have h : orbitSet1 J r jStar = ((J.erase jStar).powersetCard r).attach.map emb := by
    ext v
    simp only [mem_orbitSet1, mem_map, mem_attach, true_and]
    constructor
    · rintro ⟨hnot, heq⟩
      have hsub : v.subset ⊆ J.erase jStar := subset_erase.mpr ⟨v.subset_sub, hnot⟩
      exact ⟨⟨v.subset, mem_powersetCard.mpr ⟨hsub, v.card_eq⟩⟩, WalkVertex.ext rfl heq.symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨fun hm ↦ (mem_erase.mp ((mem_powersetCard.mp s.2).1 hm)).1 rfl, rfl⟩
  rw [h, card_map, card_attach, card_powersetCard, card_erase_of_mem hj]

theorem card_orbitSet0 (J : Finset α) (r : ℕ) {jStar : α} (hj : jStar ∈ J) :
    (orbitSet0 J r jStar).card = (J.card - 1).choose r * (J.card - 1 - r) := by
  have hcard : (orbitSet0 J r jStar).card =
      (((J.erase jStar).powersetCard r).sigma fun s ↦ (J.erase jStar) \ s).card := by
    refine Finset.card_bij (fun v _ ↦ ⟨v.subset, v.elem⟩) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hnot, hne⟩ := mem_orbitSet0.mp hv
      refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_erase.mpr ⟨v.subset_sub, hnot⟩,
        v.card_eq⟩, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, (mem_sdiff.mp v.elem_mem).1⟩,
          (mem_sdiff.mp v.elem_mem).2⟩⟩
    · intro v₁ _ v₂ _ heq
      exact WalkVertex.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.ext_iff.mp heq).2)
    · intro p hp
      obtain ⟨hs, hi⟩ := mem_sigma.mp hp
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
      obtain ⟨hiE, hiS⟩ := mem_sdiff.mp hi
      obtain ⟨hne, hiJ⟩ := mem_erase.mp hiE
      refine ⟨{ subset := p.1
                elem := p.2
                subset_sub := hsub.trans (erase_subset _ _)
                card_eq := hcard
                elem_mem := mem_sdiff.mpr ⟨hiJ, hiS⟩ },
        mem_orbitSet0.mpr ⟨fun hm ↦ (mem_erase.mp (hsub hm)).1 rfl, hne⟩, rfl⟩
  rw [hcard, Finset.card_sigma]
  trans ∑ _s ∈ (J.erase jStar).powersetCard r, (J.card - 1 - r)
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hs
    rw [card_sdiff_of_subset hsub, card_erase_of_mem hj, hc]
  · rw [sum_const, card_powersetCard, card_erase_of_mem hj, smul_eq_mul]

theorem card_orbitSet2 (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) {jStar : α} (hj : jStar ∈ J) :
    (orbitSet2 J r jStar).card = (J.card - 1).choose (r - 1) * (J.card - r) := by
  have hcard : (orbitSet2 J r jStar).card =
      (((J.erase jStar).powersetCard (r - 1)).sigma fun s ↦ (J.erase jStar) \ s).card := by
    refine Finset.card_bij (fun v _ ↦ ⟨v.subset.erase jStar, v.elem⟩) ?_ ?_ ?_
    · intro v hv
      have hmem : jStar ∈ v.subset := mem_orbitSet2.mp hv
      have hne : v.elem ≠ jStar := by
        intro heq
        exact (mem_sdiff.mp v.elem_mem).2 (heq.symm ▸ hmem)
      refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase jStar v.subset_sub,
        by rw [card_erase_of_mem hmem, v.card_eq]⟩,
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, (mem_sdiff.mp v.elem_mem).1⟩,
          fun hm ↦ (mem_sdiff.mp v.elem_mem).2 (mem_of_mem_erase hm)⟩⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have hsub : v₁.subset.erase jStar = v₂.subset.erase jStar := congrArg Sigma.fst heq
      have hel : v₁.elem = v₂.elem := eq_of_heq (Sigma.ext_iff.mp heq).2
      have hv₁' : jStar ∈ v₁.subset := mem_orbitSet2.mp hv₁
      have hv₂' : jStar ∈ v₂.subset := mem_orbitSet2.mp hv₂
      refine WalkVertex.ext ?_ hel
      rw [← insert_erase hv₁', ← insert_erase hv₂', hsub]
    · intro p hp
      obtain ⟨hs, hi⟩ := mem_sigma.mp hp
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
      obtain ⟨hiE, hiS⟩ := mem_sdiff.mp hi
      obtain ⟨hne, hiJ⟩ := mem_erase.mp hiE
      have hnot : jStar ∉ p.1 := fun hm ↦ (mem_erase.mp (hsub hm)).1 rfl
      refine ⟨{ subset := insert jStar p.1
                elem := p.2
                subset_sub := insert_subset hj (hsub.trans (erase_subset _ _))
                card_eq := by rw [card_insert_of_notMem hnot, hcard]; omega
                elem_mem := mem_sdiff.mpr ⟨hiJ, fun hm ↦ by
                  rcases mem_insert.mp hm with he | hm'
                  · exact hne he
                  · exact hiS hm'⟩ },
        mem_orbitSet2.mpr (mem_insert_self jStar p.1), ?_⟩
      exact Sigma.ext (erase_insert hnot) HEq.rfl
  rw [hcard, Finset.card_sigma]
  trans ∑ _s ∈ (J.erase jStar).powersetCard (r - 1), (J.card - r)
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hs
    rw [card_sdiff_of_subset hsub, card_erase_of_mem hj, hc]
    omega
  · rw [sum_const, card_powersetCard, card_erase_of_mem hj, smul_eq_mul]

/-- Key binomial relation `|A₂| = r * |A₁|`. -/
theorem card_orbitSet2_eq_mul_card_orbitSet1 (J : Finset α) {r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r ≤ J.card) {jStar : α} (hj : jStar ∈ J) :
    (orbitSet2 J r jStar).card = r * (orbitSet1 J r jStar).card := by
  rw [card_orbitSet2 J hr1 hj, card_orbitSet1 J r hj]
  have hr_eq : r = (r - 1) + 1 := by omega
  have hsub : J.card - 1 - (r - 1) = J.card - r := by omega
  have hch := Nat.choose_succ_right_eq (J.card - 1) (r - 1)
  rw [← hr_eq, hsub] at hch
  linarith

private theorem succ_mul_choose_eq_choose_mul_sub (m r : ℕ) (hr : r ≤ m) :
    (m + 1) * m.choose r = (m + 1).choose r * (m + 1 - r) := by
  induction m generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this; simp
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      have h1 := ih r (by omega)
      have h2 : (m + 1) * m.choose (r + 1) = (m + 1).choose (r + 1) * (m - r) := by
        by_cases h : r + 1 ≤ m
        · simpa [Nat.add_sub_add_right] using ih (r + 1) h
        · have : r = m := by omega
          subst this; simp
      have hsub1 : m + 1 - r = (m - r) + 1 := by omega
      have hsub2 : m + 1 + 1 - (r + 1) = m + 1 - r := by omega
      rw [Nat.choose_succ_succ (m + 1) r, Nat.choose_succ_succ m r, hsub2, hsub1]
      have hrec := Nat.choose_succ_succ m r
      nlinarith

/-- Key binomial relation `|WalkVertex J r| = |J| * |A₁|`. -/
theorem card_walkVertex_eq_mul_card_orbitSet1 (J : Finset α) {r : ℕ}
    (hr : r < J.card) {jStar : α} (hj : jStar ∈ J) :
    Fintype.card (WalkVertex J r) = J.card * (orbitSet1 J r jStar).card := by
  rw [card_walkVertex, card_orbitSet1 J r hj]
  have h1 : J.card = (J.card - 1) + 1 := by omega
  have h := succ_mul_choose_eq_choose_mul_sub (J.card - 1) r (by omega)
  rw [← h1] at h
  exact h.symm

/-- Normalized indicator state of a nonempty `Finset` in `EuclideanSpace ℂ ι`. -/
noncomputable def finsetUniform {ι : Type*} (S : Finset ι) [DecidablePred (· ∈ S)] :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x ↦ if x ∈ S then ((Real.sqrt S.card : ℝ)⁻¹ : ℂ) else 0

theorem finsetUniform_apply {ι : Type*} (S : Finset ι) [DecidablePred (· ∈ S)] (x : ι) :
    (finsetUniform S).ofLp x = if x ∈ S then ((Real.sqrt S.card : ℝ)⁻¹ : ℂ) else 0 := by
  rfl

theorem norm_finsetUniform {ι : Type*} [Fintype ι] (S : Finset ι) [DecidablePred (· ∈ S)]
    (hS : S.Nonempty) : ‖finsetUniform S‖ = 1 := by
  have hsq : ‖finsetUniform S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ x : ι, ‖(finsetUniform S).ofLp x‖ ^ 2 =
        ∑ _x ∈ S, ((Real.sqrt S.card : ℝ)⁻¹) ^ 2 := by
      rw [← Finset.sum_subset (subset_univ S)]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [finsetUniform, hx, abs_of_nonneg (Real.sqrt_nonneg _)]
      · intro x _ hx
        simp [finsetUniform, hx]
    rw [hsum, sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr hS).ne')
  nlinarith [norm_nonneg (finsetUniform S)]

theorem inner_finsetUniform_of_disjoint {ι : Type*} [Fintype ι] (S T : Finset ι)
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (hd : Disjoint S T) :
    @inner ℂ _ _ (finsetUniform S) (finsetUniform T) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, finsetUniform, PiLp.toLp_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hxS : x ∈ S
  · have hxT : x ∉ T := Finset.disjoint_left.mp hd hxS
    simp [hxS, hxT]
  · simp [hxS]

/-- Normalized orbit basis state `|A₀⟩`. -/
noncomputable def orbitVec0 (J : Finset α) (r : ℕ) (jStar : α) :
    EuclideanSpace ℂ (WalkVertex J r) :=
  finsetUniform (orbitSet0 J r jStar)

/-- Normalized orbit basis state `|A₁⟩`. -/
noncomputable def orbitVec1 (J : Finset α) (r : ℕ) (jStar : α) :
    EuclideanSpace ℂ (WalkVertex J r) :=
  finsetUniform (orbitSet1 J r jStar)

/-- Normalized orbit basis state `|A₂⟩`. -/
noncomputable def orbitVec2 (J : Finset α) (r : ℕ) (jStar : α) :
    EuclideanSpace ℂ (WalkVertex J r) :=
  finsetUniform (orbitSet2 J r jStar)

theorem orbitVec0_apply_of_mem_orbitSet2 (J : Finset α) (r : ℕ) (jStar : α)
    {v : WalkVertex J r} (hv : v ∈ orbitSet2 J r jStar) :
    (orbitVec0 J r jStar).ofLp v = 0 := by
  have hmem : jStar ∈ v.subset := mem_orbitSet2.mp hv
  simp [orbitVec0, finsetUniform_apply, mem_orbitSet0, hmem]

theorem orbitVec1_apply_of_mem_orbitSet2 (J : Finset α) (r : ℕ) (jStar : α)
    {v : WalkVertex J r} (hv : v ∈ orbitSet2 J r jStar) :
    (orbitVec1 J r jStar).ofLp v = 0 := by
  have hmem : jStar ∈ v.subset := mem_orbitSet2.mp hv
  simp [orbitVec1, finsetUniform_apply, mem_orbitSet1, hmem]

theorem orbitVec2_eq_finsetUniform (J : Finset α) (r : ℕ) (jStar : α) :
    orbitVec2 J r jStar = finsetUniform (orbitSet2 J r jStar) := by
  rfl

theorem orbitSet0_nonempty (J : Finset α) {r : ℕ} (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) : (orbitSet0 J r jStar).Nonempty := by
  rw [← card_pos, card_orbitSet0 J r hj]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)

theorem orbitSet1_nonempty (J : Finset α) {r : ℕ} (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) : (orbitSet1 J r jStar).Nonempty := by
  rw [← card_pos, card_orbitSet1 J r hj]
  exact Nat.choose_pos (by omega)

theorem orbitSet2_nonempty (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) : (orbitSet2 J r jStar).Nonempty := by
  rw [← card_pos, card_orbitSet2 J hr1 hj]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)

theorem norm_orbitVec0 (J : Finset α) {r : ℕ} (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) : ‖orbitVec0 J r jStar‖ = 1 :=
  norm_finsetUniform _ (orbitSet0_nonempty J hrm hj)

theorem norm_orbitVec1 (J : Finset α) {r : ℕ} (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) : ‖orbitVec1 J r jStar‖ = 1 :=
  norm_finsetUniform _ (orbitSet1_nonempty J hrm hj)

theorem norm_orbitVec2 (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) : ‖orbitVec2 J r jStar‖ = 1 :=
  norm_finsetUniform _ (orbitSet2_nonempty J hr1 hrm hj)

theorem inner_orbitVec0_orbitVec1 (J : Finset α) (r : ℕ) (jStar : α) :
    @inner ℂ _ _ (orbitVec0 J r jStar) (orbitVec1 J r jStar) = 0 := by
  apply inner_finsetUniform_of_disjoint
  rw [Finset.disjoint_left]
  intro v hv0 hv1
  exact (mem_orbitSet0.mp hv0).2 (mem_orbitSet1.mp hv1).2

theorem inner_orbitVec0_orbitVec2 (J : Finset α) (r : ℕ) (jStar : α) :
    @inner ℂ _ _ (orbitVec0 J r jStar) (orbitVec2 J r jStar) = 0 := by
  apply inner_finsetUniform_of_disjoint
  rw [Finset.disjoint_left]
  intro v hv0 hv2
  exact (mem_orbitSet0.mp hv0).1 (mem_orbitSet2.mp hv2)

theorem inner_orbitVec1_orbitVec2 (J : Finset α) (r : ℕ) (jStar : α) :
    @inner ℂ _ _ (orbitVec1 J r jStar) (orbitVec2 J r jStar) = 0 := by
  apply inner_finsetUniform_of_disjoint
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact (mem_orbitSet1.mp hv1).1 (mem_orbitSet2.mp hv2)

/-- Decomposition of `walkUniform J r` in the orthonormal orbit basis `{|A₀⟩, |A₁⟩, |A₂⟩}`. -/
theorem walkUniform_eq_orbit (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    walkUniform J r =
      ((Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) • orbitVec0 J r jStar +
      ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) • orbitVec1 J r jStar +
      ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) • orbitVec2 J r jStar := by
  have hrlt : r < J.card := by omega
  have hA1_pos : (0 : ℝ) < ((orbitSet1 J r jStar).card : ℝ) := by
    exact_mod_cast card_pos.mpr (orbitSet1_nonempty J hrm hj)
  have hm_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast (by omega : 0 < J.card)
  have hT : (Fintype.card (WalkVertex J r) : ℝ) = (J.card : ℝ) * (orbitSet1 J r jStar).card := by
    exact_mod_cast card_walkVertex_eq_mul_card_orbitSet1 J hrlt hj
  have hA0 : ((orbitSet0 J r jStar).card : ℝ) =
      (orbitSet1 J r jStar).card * ((J.card - r - 1 : ℕ) : ℝ) := by
    rw [card_orbitSet0 J r hj, card_orbitSet1 J r hj]
    have hsub : J.card - 1 - r = J.card - r - 1 := by omega
    rw [hsub]; push_cast; rfl
  have hA2 : ((orbitSet2 J r jStar).card : ℝ) = (r : ℝ) * (orbitSet1 J r jStar).card := by
    exact_mod_cast card_orbitSet2_eq_mul_card_orbitSet1 J hr1 (by omega) hj
  ext v
  simp only [walkUniform_apply, orbitVec0, orbitVec1, orbitVec2, finsetUniform, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, mem_orbitSet0, mem_orbitSet1, mem_orbitSet2]
  by_cases hmem : jStar ∈ v.subset
  · simp only [hmem, not_true_eq_false, false_and, ite_false, ite_true, mul_zero, zero_add]
    have hreal : (Real.sqrt (Fintype.card (WalkVertex J r)))⁻¹ =
        Real.sqrt ((r : ℝ) / (J.card : ℝ)) * (Real.sqrt (orbitSet2 J r jStar).card)⁻¹ := by
      rw [hT, hA2, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity)]
      have hr_pos : (0 : ℝ) < Real.sqrt r :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < r))
      have hA1s : (0 : ℝ) < Real.sqrt (orbitSet1 J r jStar).card := Real.sqrt_pos.mpr hA1_pos
      have hms : (0 : ℝ) < Real.sqrt J.card := Real.sqrt_pos.mpr hm_pos
      field_simp [hr_pos.ne', hA1s.ne', hms.ne']
    exact_mod_cast hreal
  · by_cases heq : v.elem = jStar
    · simp only [hmem, heq, ne_eq, not_false_eq_true, not_true_eq_false, and_false, and_true,
        ite_false, ite_true, mul_zero, zero_add, add_zero]
      have hreal : (Real.sqrt (Fintype.card (WalkVertex J r)))⁻¹ =
          Real.sqrt (1 / (J.card : ℝ)) * (Real.sqrt (orbitSet1 J r jStar).card)⁻¹ := by
        rw [hT, Real.sqrt_div (by positivity), Real.sqrt_one, Real.sqrt_mul (by positivity)]
        have hA1s : (0 : ℝ) < Real.sqrt (orbitSet1 J r jStar).card := Real.sqrt_pos.mpr hA1_pos
        have hms : (0 : ℝ) < Real.sqrt J.card := Real.sqrt_pos.mpr hm_pos
        field_simp [hA1s.ne', hms.ne']
      exact_mod_cast hreal
    · simp only [hmem, heq, ne_eq, not_false_eq_true, and_self, and_false, ite_true, ite_false,
        mul_zero, add_zero]
      have hreal : (Real.sqrt (Fintype.card (WalkVertex J r)))⁻¹ =
          Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) *
            (Real.sqrt (orbitSet0 J r jStar).card)⁻¹ := by
        rw [hT, hA0, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity)]
        have h0s : (0 : ℝ) < Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < J.card - r - 1))
        have hA1s : (0 : ℝ) < Real.sqrt (orbitSet1 J r jStar).card := Real.sqrt_pos.mpr hA1_pos
        have hms : (0 : ℝ) < Real.sqrt J.card := Real.sqrt_pos.mpr hm_pos
        field_simp [h0s.ne', hA1s.ne', hms.ne']
      exact_mod_cast hreal

/-! ### Explicit action of `walkDiff1` and `walkDiff2Conj` on `{|A₀⟩, |A₁⟩, |A₂⟩}` -/

theorem walkDiff1_orbitVec2 (J : Finset α) {r : ℕ} (hr : r < J.card) (jStar : α) :
    walkDiff1 J hr (orbitVec2 J r jStar) = orbitVec2 J r jStar := by
  ext v
  rw [walkDiff1_apply]
  have hne : ((J.card - r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hmem : jStar ∈ v.subset
  · have hsum : (∑ u : WalkVertex J r with u.subset = v.subset,
        (orbitVec2 J r jStar).ofLp u) =
        ((J.card - r : ℕ) : ℂ) * (orbitVec2 J r jStar).ofLp v := by
      have hcongr : ∀ u ∈ univ.filter (fun u : WalkVertex J r ↦ u.subset = v.subset),
          (orbitVec2 J r jStar).ofLp u = (orbitVec2 J r jStar).ofLp v := by
        intro u hu
        have hsu : u.subset = v.subset := (mem_filter.mp hu).2
        simp [orbitVec2, finsetUniform, mem_orbitSet2, hsu]
      rw [Finset.sum_congr rfl hcongr, sum_const, card_walkVertex_fiber J r v, nsmul_eq_mul]
    rw [hsum]
    field_simp [hne]
    ring
  · have hsum : (∑ u : WalkVertex J r with u.subset = v.subset,
        (orbitVec2 J r jStar).ofLp u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hsu : u.subset = v.subset := (mem_filter.mp hu).2
      simp [orbitVec2, finsetUniform, mem_orbitSet2, hsu, hmem]
    have hv0 : (orbitVec2 J r jStar).ofLp v = 0 := by
      simp [orbitVec2, finsetUniform, mem_orbitSet2, hmem]
    rw [hsum, hv0]
    ring

theorem walkDiff1_orbitVec1 (J : Finset α) {r : ℕ} (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    walkDiff1 J (by omega) (orbitVec1 J r jStar) =
      ((2 * Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ) •
        orbitVec0 J r jStar +
      ((-1 + 2 / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ) • orbitVec1 J r jStar := by
  have hA1_pos : (0 : ℝ) < (orbitSet1 J r jStar).card := by
    exact_mod_cast card_pos.mpr (orbitSet1_nonempty J hrm hj)
  have hA0_eq : ((orbitSet0 J r jStar).card : ℝ) =
      (orbitSet1 J r jStar).card * ((J.card - r - 1 : ℕ) : ℝ) := by
    rw [card_orbitSet0 J r hj, card_orbitSet1 J r hj]
    have hsub : J.card - 1 - r = J.card - r - 1 := by omega
    rw [hsub]; push_cast; rfl
  ext v
  rw [walkDiff1_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hmem : jStar ∈ v.subset
  · have hsum : (∑ u : WalkVertex J r with u.subset = v.subset,
        (orbitVec1 J r jStar).ofLp u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hsu : u.subset = v.subset := (mem_filter.mp hu).2
      simp [orbitVec1, finsetUniform, mem_orbitSet1, hsu, hmem]
    rw [hsum]
    simp [orbitVec0, orbitVec1, finsetUniform, mem_orbitSet0, mem_orbitSet1, hmem]
  · let uStar : WalkVertex J r :=
      ⟨v.subset, jStar, v.subset_sub, v.card_eq, mem_sdiff.mpr ⟨hj, hmem⟩⟩
    have hsum : (∑ u : WalkVertex J r with u.subset = v.subset,
        (orbitVec1 J r jStar).ofLp u) = ((Real.sqrt (orbitSet1 J r jStar).card : ℝ)⁻¹ : ℂ) := by
      rw [Finset.sum_eq_single uStar]
      · simp [uStar, orbitVec1, finsetUniform, mem_orbitSet1, hmem]
      · intro u hu hne
        have hsu : u.subset = v.subset := (mem_filter.mp hu).2
        have hel : u.elem ≠ jStar := fun h ↦ hne (WalkVertex.ext hsu h)
        simp [orbitVec1, finsetUniform, mem_orbitSet1, hel]
      · intro hnot
        exact False.elim (hnot (mem_filter.mpr ⟨mem_univ _, rfl⟩))
    rw [hsum]
    by_cases heq : v.elem = jStar
    · simp only [orbitVec0, orbitVec1, finsetUniform, mem_orbitSet0, mem_orbitSet1,
        hmem, heq, ne_eq, not_false_eq_true, not_true_eq_false, and_false, and_true,
        ite_false, ite_true, mul_zero, zero_add, PiLp.toLp_apply]
      push_cast
      ring
    · simp only [orbitVec0, orbitVec1, finsetUniform, mem_orbitSet0, mem_orbitSet1,
        hmem, heq, ne_eq, not_false_eq_true, and_self, and_false, ite_true, ite_false,
        mul_zero, add_zero, sub_zero, PiLp.toLp_apply]
      have hreal : (2 : ℝ) / ((J.card - r : ℕ) : ℝ) * (Real.sqrt (orbitSet1 J r jStar).card)⁻¹ =
          (2 * Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ)) *
            (Real.sqrt (orbitSet0 J r jStar).card)⁻¹ := by
        rw [hA0_eq, Real.sqrt_mul (by positivity)]
        have h0s : (0 : ℝ) < Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < J.card - r - 1))
        have hA1s : (0 : ℝ) < Real.sqrt (orbitSet1 J r jStar).card := Real.sqrt_pos.mpr hA1_pos
        have hmr : ((J.card - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : J.card - r ≠ 0)
        field_simp [h0s.ne', hA1s.ne', hmr]
      simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_ofNat] using congrArg Complex.ofReal hreal

theorem walkDiff1_orbitVec0 (J : Finset α) {r : ℕ} (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    walkDiff1 J (by omega) (orbitVec0 J r jStar) =
      ((1 - 2 / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ) • orbitVec0 J r jStar +
      ((2 * Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ) •
        orbitVec1 J r jStar := by
  have hA1_pos : (0 : ℝ) < (orbitSet1 J r jStar).card := by
    exact_mod_cast card_pos.mpr (orbitSet1_nonempty J hrm hj)
  have hA0_eq : ((orbitSet0 J r jStar).card : ℝ) =
      (orbitSet1 J r jStar).card * ((J.card - r - 1 : ℕ) : ℝ) := by
    rw [card_orbitSet0 J r hj, card_orbitSet1 J r hj]
    have hsub : J.card - 1 - r = J.card - r - 1 := by omega
    rw [hsub]; push_cast; rfl
  ext v
  rw [walkDiff1_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hmem : jStar ∈ v.subset
  · have hsum : (∑ u : WalkVertex J r with u.subset = v.subset,
        (orbitVec0 J r jStar).ofLp u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hsu : u.subset = v.subset := (mem_filter.mp hu).2
      simp [orbitVec0, finsetUniform, mem_orbitSet0, hsu, hmem]
    rw [hsum]
    simp [orbitVec0, orbitVec1, finsetUniform, mem_orbitSet0, mem_orbitSet1, hmem]
  · let F : Finset (WalkVertex J r) := univ.filter fun u ↦ u.subset = v.subset
    let uStar : WalkVertex J r :=
      ⟨v.subset, jStar, v.subset_sub, v.card_eq, mem_sdiff.mpr ⟨hj, hmem⟩⟩
    have huStar : uStar ∈ F := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hFcard : F.card = J.card - r := card_walkVertex_fiber J r v
    have hsum : (∑ u ∈ F, (orbitVec0 J r jStar).ofLp u) =
        ((J.card - r - 1 : ℕ) : ℂ) * ((Real.sqrt (orbitSet0 J r jStar).card : ℝ)⁻¹ : ℂ) := by
      rw [← Finset.add_sum_erase _ _ huStar]
      have h0 : (orbitVec0 J r jStar).ofLp uStar = 0 := by
        simp [uStar, orbitVec0, finsetUniform, mem_orbitSet0]
      rw [h0, zero_add]
      have hcongr : ∀ u ∈ F.erase uStar, (orbitVec0 J r jStar).ofLp u =
          ((Real.sqrt (orbitSet0 J r jStar).card : ℝ)⁻¹ : ℂ) := by
        intro u hu
        have hne : u ≠ uStar := (mem_erase.mp hu).1
        have hsu : u.subset = v.subset := (mem_filter.mp (mem_erase.mp hu).2).2
        have hel : u.elem ≠ jStar := fun h ↦ hne (WalkVertex.ext hsu h)
        simp [orbitVec0, finsetUniform, mem_orbitSet0, hsu, hmem, hel]
      rw [Finset.sum_congr rfl hcongr, sum_const, card_erase_of_mem huStar, hFcard, nsmul_eq_mul]
    rw [show (∑ u : WalkVertex J r with u.subset = v.subset, (orbitVec0 J r jStar).ofLp u) =
        ((J.card - r - 1 : ℕ) : ℂ) * ((Real.sqrt (orbitSet0 J r jStar).card : ℝ)⁻¹ : ℂ) from hsum]
    have hmr : ((J.card - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : J.card - r ≠ 0)
    have hmr_sub : ((J.card - r - 1 : ℕ) : ℝ) = ((J.card - r : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    by_cases heq : v.elem = jStar
    · simp only [orbitVec0, orbitVec1, finsetUniform, mem_orbitSet0, mem_orbitSet1,
        hmem, heq, ne_eq, not_false_eq_true, not_true_eq_false, and_false, and_true,
        ite_false, ite_true, mul_zero, zero_add, sub_zero, PiLp.toLp_apply]
      have hreal : (2 : ℝ) / ((J.card - r : ℕ) : ℝ) *
            (((J.card - r - 1 : ℕ) : ℝ) * (Real.sqrt (orbitSet0 J r jStar).card)⁻¹) =
          (2 * Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ)) *
            (Real.sqrt (orbitSet1 J r jStar).card)⁻¹ := by
        rw [hA0_eq, Real.sqrt_mul (by positivity)]
        have h0s : (0 : ℝ) < Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < J.card - r - 1))
        have hA1s : (0 : ℝ) < Real.sqrt (orbitSet1 J r jStar).card := Real.sqrt_pos.mpr hA1_pos
        have hsq : Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) ^ 2 = ((J.card - r - 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        field_simp [h0s.ne', hA1s.ne', hmr]
        nlinarith [hsq]
      simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_ofNat] using congrArg Complex.ofReal hreal
    · simp only [orbitVec0, orbitVec1, finsetUniform, mem_orbitSet0, mem_orbitSet1,
        hmem, heq, ne_eq, not_false_eq_true, and_self, and_false, ite_true, ite_false,
        mul_zero, add_zero, PiLp.toLp_apply]
      have hreal : (2 : ℝ) / ((J.card - r : ℕ) : ℝ) *
            (((J.card - r - 1 : ℕ) : ℝ) * (Real.sqrt (orbitSet0 J r jStar).card)⁻¹) -
            (Real.sqrt (orbitSet0 J r jStar).card)⁻¹ =
          (1 - 2 / ((J.card - r : ℕ) : ℝ)) * (Real.sqrt (orbitSet0 J r jStar).card)⁻¹ := by
        rw [hmr_sub]
        field_simp [hmr]
        ring
      simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat] using
        congrArg Complex.ofReal hreal

/-- Conjugated step-3 diffusion `walkRemove ∘ walkDiff2 ∘ walkInsert` on `WalkVertex J r`. -/
noncomputable def walkDiff2Conj (J : Finset α) (r : ℕ) :
    EuclideanSpace ℂ (WalkVertex J r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (WalkVertex J r) :=
  (walkInsert J r).trans ((walkDiff2 J r).trans (walkRemove J r))

theorem walkStep_eq_walkDiff2Conj (J : Finset α) {r : ℕ} (hr : r < J.card)
    (ψ : EuclideanSpace ℂ (WalkVertex J r)) :
    walkStep J hr ψ = walkDiff2Conj J r (walkDiff1 J hr ψ) := by
  rw [walkStep_apply]
  rfl

theorem walkDiff2Conj_apply (J : Finset α) (r : ℕ)
    (ψ : EuclideanSpace ℂ (WalkVertex J r)) (v : WalkVertex J r) :
    (walkDiff2Conj J r ψ).ofLp v =
      (2 / ((r + 1 : ℕ) : ℂ)) *
        (∑ u : WalkVertex J r with insert u.elem u.subset = insert v.elem v.subset, ψ.ofLp u) -
        ψ.ofLp v := by
  simp only [walkDiff2Conj, LinearIsometryEquiv.trans_apply, walkRemove_apply, walkDiff2_apply,
    walkInsert_apply, walkInsertEquiv_subset, Equiv.symm_apply_apply]
  congr 2
  refine Finset.sum_bij (fun w _ ↦ (walkInsertEquiv J r).symm w) ?_ ?_ ?_ ?_
  · intro w hw
    have hsw : w.subset = insert v.elem v.subset := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [walkInsertEquiv_symm_subset, walkInsertEquiv_symm_elem, insert_erase w.elem_mem]
      using hsw
  · intro w₁ _ w₂ _ h
    exact (walkInsertEquiv J r).symm.injective h
  · intro u hu
    refine ⟨walkInsertEquiv J r u, ?_, Equiv.symm_apply_apply _ _⟩
    exact mem_filter.mpr ⟨mem_univ _, by rw [walkInsertEquiv_subset]; exact (mem_filter.mp hu).2⟩
  · intro w _
    rfl

private theorem card_mid_fiber_vertex (J : Finset α) (r : ℕ) (v : WalkVertex J r) :
    (univ.filter fun u : WalkVertex J r ↦
      insert u.elem u.subset = insert v.elem v.subset).card = r + 1 := by
  have hcard : (univ.filter fun u : WalkVertex J r ↦
      insert u.elem u.subset = insert v.elem v.subset).card = (insert v.elem v.subset).card := by
    refine Finset.card_bij (fun u _ ↦ u.elem) ?_ ?_ ?_
    · intro u hu
      exact (mem_filter.mp hu).2 ▸ mem_insert_self u.elem u.subset
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : insert u₁.elem u₁.subset = insert v.elem v.subset := (mem_filter.mp hu₁).2
      have h2 : insert u₂.elem u₂.subset = insert v.elem v.subset := (mem_filter.mp hu₂).2
      refine WalkVertex.ext ?_ heq
      have he : insert u₁.elem u₁.subset = insert u₂.elem u₂.subset := h1.trans h2.symm
      rw [← erase_insert (mem_sdiff.mp u₁.elem_mem).2, ← erase_insert (mem_sdiff.mp u₂.elem_mem).2,
        he, heq]
    · intro x hx
      refine ⟨{ subset := (insert v.elem v.subset).erase x
                elem := x
                subset_sub := (erase_subset _ _).trans
                  (insert_subset (mem_sdiff.mp v.elem_mem).1 v.subset_sub)
                card_eq := by
                  rw [card_erase_of_mem hx, card_insert_of_notMem (mem_sdiff.mp v.elem_mem).2,
                    v.card_eq, Nat.add_sub_cancel]
                elem_mem := mem_sdiff.mpr
                  ⟨insert_subset (mem_sdiff.mp v.elem_mem).1 v.subset_sub hx, notMem_erase _ _⟩ },
        mem_filter.mpr ⟨mem_univ _, insert_erase hx⟩, rfl⟩
  rw [hcard, card_insert_of_notMem (mem_sdiff.mp v.elem_mem).2, v.card_eq]

theorem walkDiff2Conj_orbitVec0 (J : Finset α) (r : ℕ) (jStar : α) :
    walkDiff2Conj J r (orbitVec0 J r jStar) = orbitVec0 J r jStar := by
  ext v
  rw [walkDiff2Conj_apply]
  have hne : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  by_cases hmem : jStar ∈ insert v.elem v.subset
  · have hv0 : (orbitVec0 J r jStar).ofLp v = 0 := by
      rcases mem_insert.mp hmem with h | hm
      · simp [orbitVec0, finsetUniform, mem_orbitSet0, h.symm]
      · simp [orbitVec0, finsetUniform, mem_orbitSet0, hm]
    have hsum : (∑ u : WalkVertex J r with insert u.elem u.subset = insert v.elem v.subset,
        (orbitVec0 J r jStar).ofLp u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hsu : jStar ∈ insert u.elem u.subset := (mem_filter.mp hu).2.symm ▸ hmem
      rcases mem_insert.mp hsu with h | hm
      · simp [orbitVec0, finsetUniform, mem_orbitSet0, h.symm]
      · simp [orbitVec0, finsetUniform, mem_orbitSet0, hm]
    rw [hsum, hv0]
    ring
  · have hnot_el : v.elem ≠ jStar := fun h ↦ hmem (h ▸ mem_insert_self _ _)
    have hnot_sub : jStar ∉ v.subset := fun h ↦ hmem (mem_insert_of_mem h)
    have hsum : (∑ u : WalkVertex J r with insert u.elem u.subset = insert v.elem v.subset,
        (orbitVec0 J r jStar).ofLp u) =
        ((r + 1 : ℕ) : ℂ) * (orbitVec0 J r jStar).ofLp v := by
      have hcongr : ∀ u ∈ univ.filter (fun u : WalkVertex J r ↦
          insert u.elem u.subset = insert v.elem v.subset),
          (orbitVec0 J r jStar).ofLp u = (orbitVec0 J r jStar).ofLp v := by
        intro u hu
        have hsu : jStar ∉ insert u.elem u.subset := (mem_filter.mp hu).2.symm ▸ hmem
        have hel : u.elem ≠ jStar := fun h ↦ hsu (h ▸ mem_insert_self _ _)
        have hsub : jStar ∉ u.subset := fun h ↦ hsu (mem_insert_of_mem h)
        simp [orbitVec0, finsetUniform, mem_orbitSet0, hnot_el, hnot_sub, hel, hsub]
      rw [Finset.sum_congr rfl hcongr, sum_const, card_mid_fiber_vertex, nsmul_eq_mul]
    rw [hsum]
    field_simp [hne]
    ring

theorem walkDiff2Conj_orbitVec1 (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r)
    (hrm : r + 2 ≤ J.card) {jStar : α} (hj : jStar ∈ J) :
    walkDiff2Conj J r (orbitVec1 J r jStar) =
      ((-1 + 2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) • orbitVec1 J r jStar +
      ((2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) • orbitVec2 J r jStar := by
  have hA1_pos : (0 : ℝ) < (orbitSet1 J r jStar).card := by
    exact_mod_cast card_pos.mpr (orbitSet1_nonempty J hrm hj)
  have hA2_eq : ((orbitSet2 J r jStar).card : ℝ) = (r : ℝ) * (orbitSet1 J r jStar).card := by
    exact_mod_cast card_orbitSet2_eq_mul_card_orbitSet1 J hr1 (by omega) hj
  ext v
  rw [walkDiff2Conj_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hmem : jStar ∈ insert v.elem v.subset
  · let uStar : WalkVertex J r :=
      { subset := (insert v.elem v.subset).erase jStar
        elem := jStar
        subset_sub := (erase_subset _ _).trans
          (insert_subset (mem_sdiff.mp v.elem_mem).1 v.subset_sub)
        card_eq := by
          rw [card_erase_of_mem hmem, card_insert_of_notMem (mem_sdiff.mp v.elem_mem).2,
            v.card_eq, Nat.add_sub_cancel]
        elem_mem := mem_sdiff.mpr ⟨hj, notMem_erase _ _⟩ }
    have hsum : (∑ u : WalkVertex J r with insert u.elem u.subset = insert v.elem v.subset,
        (orbitVec1 J r jStar).ofLp u) = ((Real.sqrt (orbitSet1 J r jStar).card : ℝ)⁻¹ : ℂ) := by
      rw [Finset.sum_eq_single uStar]
      · simp [uStar, orbitVec1, finsetUniform, mem_orbitSet1]
      · intro u hu hne
        have hsu : insert u.elem u.subset = insert v.elem v.subset := (mem_filter.mp hu).2
        have hel : u.elem ≠ jStar := by
          intro he
          apply hne
          refine WalkVertex.ext ?_ he
          change u.subset = (insert v.elem v.subset).erase jStar
          rw [← hsu, he, erase_insert (he ▸ (mem_sdiff.mp u.elem_mem).2)]
        simp [orbitVec1, finsetUniform, mem_orbitSet1, hel]
      · intro hnot
        exact False.elim (hnot (mem_filter.mpr ⟨mem_univ _, insert_erase hmem⟩))
    rw [hsum]
    by_cases hsub : jStar ∈ v.subset
    · simp only [orbitVec1, orbitVec2, finsetUniform, mem_orbitSet1, mem_orbitSet2,
        hsub, not_true_eq_false, false_and, ite_false, ite_true, mul_zero, zero_add,
        sub_zero, PiLp.toLp_apply]
      have hreal : (2 : ℝ) / ((r + 1 : ℕ) : ℝ) * (Real.sqrt (orbitSet1 J r jStar).card)⁻¹ =
          (2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ)) * (Real.sqrt (orbitSet2 J r jStar).card)⁻¹ := by
        rw [hA2_eq, Real.sqrt_mul (by positivity)]
        have hrs : (0 : ℝ) < Real.sqrt r :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < r))
        have hA1s : (0 : ℝ) < Real.sqrt (orbitSet1 J r jStar).card := Real.sqrt_pos.mpr hA1_pos
        have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hrs.ne', hA1s.ne', hr1_ne]
      simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_ofNat] using congrArg Complex.ofReal hreal
    · have heq : v.elem = jStar := by
        rcases mem_insert.mp hmem with h | h
        · exact h.symm
        · exact False.elim (hsub h)
      simp only [orbitVec1, orbitVec2, finsetUniform, mem_orbitSet1, mem_orbitSet2,
        hsub, heq, not_false_eq_true, and_self, ite_true, ite_false, mul_zero, add_zero,
        PiLp.toLp_apply]
      push_cast
      ring
  · have hnot_el : v.elem ≠ jStar := fun h ↦ hmem (h ▸ mem_insert_self _ _)
    have hnot_sub : jStar ∉ v.subset := fun h ↦ hmem (mem_insert_of_mem h)
    have hsum : (∑ u : WalkVertex J r with insert u.elem u.subset = insert v.elem v.subset,
        (orbitVec1 J r jStar).ofLp u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hsu : jStar ∉ insert u.elem u.subset := (mem_filter.mp hu).2.symm ▸ hmem
      have hel : u.elem ≠ jStar := fun h ↦ hsu (h ▸ mem_insert_self _ _)
      simp [orbitVec1, finsetUniform, mem_orbitSet1, hel]
    rw [hsum]
    simp [orbitVec1, orbitVec2, finsetUniform, mem_orbitSet1, mem_orbitSet2, hnot_el, hnot_sub]

theorem walkDiff2Conj_orbitVec2 (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r)
    (hrm : r + 2 ≤ J.card) {jStar : α} (hj : jStar ∈ J) :
    walkDiff2Conj J r (orbitVec2 J r jStar) =
      ((2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) • orbitVec1 J r jStar +
      ((1 - 2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) • orbitVec2 J r jStar := by
  have hA1_pos : (0 : ℝ) < (orbitSet1 J r jStar).card := by
    exact_mod_cast card_pos.mpr (orbitSet1_nonempty J hrm hj)
  have hA2_eq : ((orbitSet2 J r jStar).card : ℝ) = (r : ℝ) * (orbitSet1 J r jStar).card := by
    exact_mod_cast card_orbitSet2_eq_mul_card_orbitSet1 J hr1 (by omega) hj
  ext v
  rw [walkDiff2Conj_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hmem : jStar ∈ insert v.elem v.subset
  · let F : Finset (WalkVertex J r) :=
      univ.filter fun u ↦ insert u.elem u.subset = insert v.elem v.subset
    let uStar : WalkVertex J r :=
      { subset := (insert v.elem v.subset).erase jStar
        elem := jStar
        subset_sub := (erase_subset _ _).trans
          (insert_subset (mem_sdiff.mp v.elem_mem).1 v.subset_sub)
        card_eq := by
          rw [card_erase_of_mem hmem, card_insert_of_notMem (mem_sdiff.mp v.elem_mem).2,
            v.card_eq, Nat.add_sub_cancel]
        elem_mem := mem_sdiff.mpr ⟨hj, notMem_erase _ _⟩ }
    have huStar : uStar ∈ F := mem_filter.mpr ⟨mem_univ _, insert_erase hmem⟩
    have hsum : (∑ u ∈ F, (orbitVec2 J r jStar).ofLp u) =
        (r : ℂ) * ((Real.sqrt (orbitSet2 J r jStar).card : ℝ)⁻¹ : ℂ) := by
      rw [← Finset.add_sum_erase _ _ huStar]
      have h0 : (orbitVec2 J r jStar).ofLp uStar = 0 := by
        simp [uStar, orbitVec2, finsetUniform, mem_orbitSet2]
      rw [h0, zero_add]
      have hcongr : ∀ u ∈ F.erase uStar, (orbitVec2 J r jStar).ofLp u =
          ((Real.sqrt (orbitSet2 J r jStar).card : ℝ)⁻¹ : ℂ) := by
        intro u hu
        have hne : u ≠ uStar := (mem_erase.mp hu).1
        have hsu : insert u.elem u.subset = insert v.elem v.subset :=
          (mem_filter.mp (mem_erase.mp hu).2).2
        have hjmem : jStar ∈ insert u.elem u.subset := hsu.symm ▸ hmem
        have hel : u.elem ≠ jStar := by
          intro he
          apply hne
          refine WalkVertex.ext ?_ he
          change u.subset = (insert v.elem v.subset).erase jStar
          rw [← hsu, he, erase_insert (he ▸ (mem_sdiff.mp u.elem_mem).2)]
        have hsub : jStar ∈ u.subset := by
          rcases mem_insert.mp hjmem with h | h
          · exact False.elim (hel h.symm)
          · exact h
        simp [orbitVec2, finsetUniform, mem_orbitSet2, hsub]
      rw [Finset.sum_congr rfl hcongr, sum_const, card_erase_of_mem huStar,
        card_mid_fiber_vertex, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [show (∑ u : WalkVertex J r with insert u.elem u.subset = insert v.elem v.subset,
        (orbitVec2 J r jStar).ofLp u) =
        (r : ℂ) * ((Real.sqrt (orbitSet2 J r jStar).card : ℝ)⁻¹ : ℂ) from hsum]
    by_cases hsub : jStar ∈ v.subset
    · simp only [orbitVec1, orbitVec2, finsetUniform, mem_orbitSet1, mem_orbitSet2,
        hsub, not_true_eq_false, false_and, ite_false, ite_true, mul_zero, zero_add,
        PiLp.toLp_apply]
      have hreal : (2 : ℝ) / ((r + 1 : ℕ) : ℝ) *
            ((r : ℝ) * (Real.sqrt (orbitSet2 J r jStar).card)⁻¹) -
            (Real.sqrt (orbitSet2 J r jStar).card)⁻¹ =
          (1 - 2 / ((r + 1 : ℕ) : ℝ)) * (Real.sqrt (orbitSet2 J r jStar).card)⁻¹ := by
        have hr1_ne' : (r : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hr1_ne']
        ring
      simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat] using
        congrArg Complex.ofReal hreal
    · have heq : v.elem = jStar := by
        rcases mem_insert.mp hmem with h | h
        · exact h.symm
        · exact False.elim (hsub h)
      simp only [orbitVec1, orbitVec2, finsetUniform, mem_orbitSet1, mem_orbitSet2,
        hsub, heq, not_false_eq_true, and_self, ite_true, ite_false, mul_zero, add_zero,
        sub_zero, PiLp.toLp_apply]
      have hreal : (2 : ℝ) / ((r + 1 : ℕ) : ℝ) *
            ((r : ℝ) * (Real.sqrt (orbitSet2 J r jStar).card)⁻¹) =
          (2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ)) * (Real.sqrt (orbitSet1 J r jStar).card)⁻¹ := by
        rw [hA2_eq, Real.sqrt_mul (by positivity)]
        have hrs : (0 : ℝ) < Real.sqrt r :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < r))
        have hA1s : (0 : ℝ) < Real.sqrt (orbitSet1 J r jStar).card := Real.sqrt_pos.mpr hA1_pos
        have hsq : Real.sqrt r ^ 2 = (r : ℝ) := Real.sq_sqrt (Nat.cast_nonneg r)
        have hr1_ne' : (r : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hrs.ne', hA1s.ne', hr1_ne']
        nlinarith [hsq]
      simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_ofNat] using congrArg Complex.ofReal hreal
  · have hnot_el : v.elem ≠ jStar := fun h ↦ hmem (h ▸ mem_insert_self _ _)
    have hnot_sub : jStar ∉ v.subset := fun h ↦ hmem (mem_insert_of_mem h)
    have hsum : (∑ u : WalkVertex J r with insert u.elem u.subset = insert v.elem v.subset,
        (orbitVec2 J r jStar).ofLp u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hsu : jStar ∉ insert u.elem u.subset := (mem_filter.mp hu).2.symm ▸ hmem
      have hsub : jStar ∉ u.subset := fun h ↦ hsu (mem_insert_of_mem h)
      simp [orbitVec2, finsetUniform, mem_orbitSet2, hsub]
    rw [hsum]
    simp [orbitVec1, orbitVec2, finsetUniform, mem_orbitSet1, mem_orbitSet2, hnot_el, hnot_sub]

end WalkOrbits

end Papers.arxiv_2309_13548
