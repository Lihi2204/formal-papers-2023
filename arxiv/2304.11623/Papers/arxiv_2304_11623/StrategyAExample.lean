module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior: A Universal
   Solution", arXiv:2304.11623 (v1), https://arxiv.org/abs/2304.11623. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11623.StrategyADoF

/-!
# Worked Example for Strategy A

Formalization of the concrete worked example for Strategy A with `P = 3`, `t = 1` (`γ = 1/3`),
`α = 6`, `β = 3`, `Q = 3`, `η̂ = 4`, profile sizes `η = (5, 4, 3)`, and channel vectors in
`EuclideanSpace ℂ (Fin 6)` from `arXiv:2304.11623v1`, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2304_11623.exREta`, `exREta_def`, `antitone_exREta`: concrete profile size
  assignment `η = (5, 4, 3)` and its antitonicity.
- `Papers.arxiv_2304_11623.exRChannel`, `exRChannel_def`: concrete channel vectors in
  `EuclideanSpace ℂ (Fin 6)` built from `EuclideanSpace.basisFun (Fin 6) ℂ`.
- `Papers.arxiv_2304_11623.exR_counts`: verification of `totalUsers`, `ccCount`, `ucCount`,
  `strategyABetaPrime`, `strategyATM`, `strategyAJM`, `strategyAJU`, `strategyATU`,
  `strategyADoFSlot`, and `strategyADoFRate`.
- `Papers.arxiv_2304_11623.exR_blocks_and_slots`: explicit user blocks `R_{0,0}`, `R_{0,1}`,
  `R_{0,2}`, `R_{0,3}`, `R_{2,0}`, padded slot `S_{2,3} = ∅`, tail profile `{1, 2} ∈ M_0`, and
  `|T_{0,0,{1,2}}| = 9`.
- `Papers.arxiv_2304_11623.exR_linearIndepOn`: linear independence of `exRChannel` on each
  active interference set `G_{0,0,{1,2},Λ}` for `Λ ∈ {{0}, {1}, {2}}`.
- `Papers.arxiv_2304_11623.exR_decoding`: interference-free Strategy A decoding across all
  served users in `T_{0,0,{1,2}}`, explicit simplification to `sym u₀ {1} + sym u₀ {2}` at user
  `u₀ = (0, 0)`, and zero-forcing biorthogonality checks on `G_{0,0,{1,2},{2}}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.11623v1`):
- Appendix `\label{exmp: R}`: `exREta`, `exRChannel`, `exR_counts`, `exR_blocks_and_slots`,
  `exR_linearIndepOn`, `exR_decoding`.
-/

namespace Papers.arxiv_2304_11623

public section

section StrategyAExample

/-- Concrete profile size assignment `η = (5, 4, 3)` for the Strategy A worked example. -/
def exREta : Fin 3 → ℕ := ![5, 4, 3]

theorem exREta_def : exREta = ![5, 4, 3] := by rfl

@[simp]
theorem exREta_apply (p : Fin 3) : exREta p = ![5, 4, 3] p := by rfl

/-- Antitonicity of the worked-example profile sizes `exREta = (5, 4, 3)`. -/
theorem antitone_exREta : Antitone exREta := by
  intro a b hab
  rw [exREta_def]
  fin_cases a <;> fin_cases b <;> simp at hab ⊢

private theorem exR_delta_0 : delta 4 exREta 0 = 4 := by
  rw [delta_apply, exREta_apply]
  decide

private theorem exR_delta_1 : delta 4 exREta 1 = 4 := by
  rw [delta_apply, exREta_apply]
  decide

private theorem exR_delta_2 : delta 4 exREta 2 = 3 := by
  rw [delta_apply, exREta_apply]
  decide

private theorem exR_phiA_0 : phiA 3 4 exREta 0 = 4 := by
  rw [phiA_apply, exR_delta_0]
  decide

private theorem exR_phiA_1 : phiA 3 4 exREta 1 = 4 := by
  rw [phiA_apply, exR_delta_1]
  decide

private theorem exR_phiA_2 : phiA 3 4 exREta 2 = 3 := by
  rw [phiA_apply, exR_delta_2]
  decide

/-- Concrete channel vectors in `EuclideanSpace ℂ (Fin 6)` for the worked example, assigning
standard basis vectors `e 0..e 2` to profile `0` users, `e 3..e 5` to profile `1` users, and
`e 0 + e 3`, `e 1 + e 4`, `e 2 + e 5` to profile `2` users (and `0` elsewhere). -/
noncomputable def exRChannel (u : User exREta) : EuclideanSpace ℂ (Fin 6) :=
  match u.1.1, u.2.1 with
  | 0, 0 => EuclideanSpace.basisFun (Fin 6) ℂ 0
  | 0, 1 => EuclideanSpace.basisFun (Fin 6) ℂ 1
  | 0, 2 => EuclideanSpace.basisFun (Fin 6) ℂ 2
  | 1, 0 => EuclideanSpace.basisFun (Fin 6) ℂ 3
  | 1, 1 => EuclideanSpace.basisFun (Fin 6) ℂ 4
  | 1, 2 => EuclideanSpace.basisFun (Fin 6) ℂ 5
  | 2, 0 => EuclideanSpace.basisFun (Fin 6) ℂ 0 + EuclideanSpace.basisFun (Fin 6) ℂ 3
  | 2, 1 => EuclideanSpace.basisFun (Fin 6) ℂ 1 + EuclideanSpace.basisFun (Fin 6) ℂ 4
  | 2, 2 => EuclideanSpace.basisFun (Fin 6) ℂ 2 + EuclideanSpace.basisFun (Fin 6) ℂ 5
  | _, _ => 0

theorem exRChannel_def :
    exRChannel = fun u : User exREta ↦
      match u.1.1, u.2.1 with
      | 0, 0 => EuclideanSpace.basisFun (Fin 6) ℂ 0
      | 0, 1 => EuclideanSpace.basisFun (Fin 6) ℂ 1
      | 0, 2 => EuclideanSpace.basisFun (Fin 6) ℂ 2
      | 1, 0 => EuclideanSpace.basisFun (Fin 6) ℂ 3
      | 1, 1 => EuclideanSpace.basisFun (Fin 6) ℂ 4
      | 1, 2 => EuclideanSpace.basisFun (Fin 6) ℂ 5
      | 2, 0 => EuclideanSpace.basisFun (Fin 6) ℂ 0 + EuclideanSpace.basisFun (Fin 6) ℂ 3
      | 2, 1 => EuclideanSpace.basisFun (Fin 6) ℂ 1 + EuclideanSpace.basisFun (Fin 6) ℂ 4
      | 2, 2 => EuclideanSpace.basisFun (Fin 6) ℂ 2 + EuclideanSpace.basisFun (Fin 6) ℂ 5
      | _, _ => 0 := by
  rfl

private theorem exRChannel_coord {u : User exREta} (hu : u.2.1 < 3) (i : Fin 6) :
    (exRChannel u) i =
      if u.1 = 0 then (if i.1 = u.2.1 then 1 else 0)
      else if u.1 = 1 then (if i.1 = u.2.1 + 3 then 1 else 0)
      else (if i.1 = u.2.1 ∨ i.1 = u.2.1 + 3 then 1 else 0) := by
  rcases u with ⟨p, j⟩
  simp only at hu ⊢
  fin_cases p <;> rcases (show j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 by omega) with hj | hj | hj <;>
    fin_cases i <;>
    simp [exRChannel, hj, PiLp.add_apply]

/-- Exact user counts, CC/UC transmission counts, and slot-count / subpacket-rate DoF values for
the Strategy A worked example (`P = 3`, `t = 1`, `α = 6`, `β = 3`, `Q = 3`, `η̂ = 4`). -/
theorem exR_counts :
    totalUsers exREta = 12 ∧
    ccCount 4 exREta = 11 ∧
    ucCount 4 exREta = 1 ∧
    strategyABetaPrime 3 1 3 3 = 3 ∧
    strategyATM 3 4 3 exREta (by decide) (le_refl 3) = 4 ∧
    strategyAJM 3 4 3 exREta (by decide) (le_refl 3) = 33 ∧
    strategyAJU 3 1 3 3 4 exREta = 6 ∧
    strategyATU 3 6 3 4 1 3 exREta = 6 ∧
    strategyADoFSlot 6 3 4 1 3 exREta (by decide) (le_refl 3) = (39 : ℝ) / 10 ∧
    strategyADoFRate 6 3 4 1 3 exREta (by decide) (le_refl 3) = (36 : ℝ) / 7 := by
  have htot : totalUsers exREta = 12 := by
    rw [totalUsers_def, Fin.sum_univ_three]
    simp [exREta_apply]
  have hcc : ccCount 4 exREta = 11 := by
    rw [ccCount_def, Fin.sum_univ_three]
    simp [delta_apply, exREta_apply]
  have huc : ucCount 4 exREta = 1 := by
    rw [ucCount_def, Fin.sum_univ_three]
    simp [delta_apply, exREta_apply]
  have hbp : strategyABetaPrime 3 1 3 3 = 3 := by
    rw [strategyABetaPrime_apply]
    decide
  have hTM : strategyATM 3 4 3 exREta (by decide) (le_refl 3) = 4 := by
    rw [strategyATM_eq, Fin.sum_univ_one]
    simp [strategyAD_apply, phiA_apply, delta_apply, exREta_apply]
  have hJM : strategyAJM 3 4 3 exREta (by decide) (le_refl 3) = 33 := by
    rw [strategyAJM_eq 3 4 3 antitone_exREta (by decide) (le_refl 3), hcc]
    decide
  have hJU : strategyAJU 3 1 3 3 4 exREta = 6 := by
    rw [strategyAJU_eq, huc, hbp]
    decide
  have hTU : strategyATU 3 6 3 4 1 3 exREta = 6 := by
    have hne : ucCount 4 exREta ≠ 0 := by omega
    rw [strategyATU_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), huc, hbp]
    norm_num
  have hslot : strategyADoFSlot 6 3 4 1 3 exREta (by decide) (le_refl 3) = (39 : ℝ) / 10 := by
    rw [strategyADoFSlot_def, hJM, hJU, hTM, hTU]
    norm_num
  have hrate : strategyADoFRate 6 3 4 1 3 exREta (by decide) (le_refl 3) = (36 : ℝ) / 7 := by
    rw [strategyADoFRate_def, hJM, hJU, hTM, hTU]
    norm_num
  exact ⟨htot, hcc, huc, hbp, hTM, hJM, hJU, hTU, hslot, hrate⟩

private theorem exR_ccUser_eq {p : Fin 3} {i : Fin (delta 4 exREta p)} {k : ℕ}
    (hk : k < exREta p) (hi : i.1 = k) :
    ccUser 4 exREta p i = (⟨p, ⟨k, hk⟩⟩ : User exREta) := by
  refine Sigma.ext (ccUser_fst 4 exREta p i) ?_
  refine (Fin.heq_ext_iff (congrArg exREta (ccUser_fst 4 exREta p i))).mpr ?_
  rw [ccUser_snd_val, hi]

private theorem exR_block_0_eq (j : ℕ) (hj : j < phiA 3 4 exREta 0)
    {k₀ k₁ k₂ : ℕ} (hk₀ : k₀ < exREta 0) (hk₁ : k₁ < exREta 0) (hk₂ : k₂ < exREta 0)
    (e₀ : j % 4 = k₀) (e₁ : (1 + j) % 4 = k₁) (e₂ : (2 + j) % 4 = k₂) :
    strategyABlock 3 4 exREta 0 ⟨j, hj⟩ =
      {⟨0, ⟨k₀, hk₀⟩⟩, ⟨0, ⟨k₁, hk₁⟩⟩, ⟨0, ⟨k₂, hk₂⟩⟩} := by
  have hlt : 3 < delta 4 exREta 0 := by rw [exR_delta_0]; decide
  rw [strategyABlock_of_lt hlt]
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; exact exR_ccUser_eq hk₀ (by dsimp only; rw [exR_delta_0, zero_add]; exact e₀)
    · right; left; exact exR_ccUser_eq hk₁ (by dsimp only; rw [exR_delta_0]; exact e₁)
    · right; right; exact exR_ccUser_eq hk₂ (by dsimp only; rw [exR_delta_0]; exact e₂)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, exR_ccUser_eq hk₀ (by
        dsimp only; rw [exR_delta_0, Fin.val_zero, zero_add]; exact e₀)⟩
    · exact ⟨1, exR_ccUser_eq hk₁ (by dsimp only; rw [exR_delta_0]; exact e₁)⟩
    · exact ⟨2, exR_ccUser_eq hk₂ (by dsimp only; rw [exR_delta_0]; exact e₂)⟩

private theorem exR_block_1_zero :
    strategyABlock 3 4 exREta 1 ⟨0, by rw [exR_phiA_1]; decide⟩ =
      {⟨1, ⟨0, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩, ⟨1, ⟨2, by decide⟩⟩} := by
  have hlt : 3 < delta 4 exREta 1 := by rw [exR_delta_1]; decide
  rw [strategyABlock_of_lt hlt]
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; exact exR_ccUser_eq (by decide) (by dsimp only; rw [exR_delta_1])
    · right; left; exact exR_ccUser_eq (by decide) (by dsimp only; rw [exR_delta_1])
    · right; right; exact exR_ccUser_eq (by decide) (by dsimp only; rw [exR_delta_1])
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, exR_ccUser_eq (by decide) (by dsimp only; rw [exR_delta_1]; decide)⟩
    · exact ⟨1, exR_ccUser_eq (by decide) (by dsimp only; rw [exR_delta_1]; decide)⟩
    · exact ⟨2, exR_ccUser_eq (by decide) (by dsimp only; rw [exR_delta_1]; decide)⟩

private theorem exR_block_2_zero :
    strategyABlock 3 4 exREta 2 ⟨0, by rw [exR_phiA_2]; decide⟩ =
      {⟨2, ⟨0, by decide⟩⟩, ⟨2, ⟨1, by decide⟩⟩, ⟨2, ⟨2, by decide⟩⟩} := by
  have hle : delta 4 exREta 2 ≤ 3 := by rw [exR_delta_2]
  rw [strategyABlock_of_le hle]
  ext u
  rw [mem_ccProfileUsers_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hi⟩
    rcases u with ⟨p, j⟩
    simp only at hp hi
    subst hp
    rw [exR_delta_2] at hi
    fin_cases j <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨rfl, by rw [exR_delta_2]; decide⟩

private theorem exR_slot_0_0 :
    strategyASlot' 3 4 exREta 0 0 =
      {⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩, ⟨0, ⟨2, by decide⟩⟩} := by
  have hc : 0 < phiA 3 4 exREta 0 := by rw [exR_phiA_0]; decide
  rw [strategyASlot'_eq_strategyABlock 3 4 exREta 0 hc]
  exact exR_block_0_eq 0 hc (by decide) (by decide) (by decide) rfl rfl rfl

private theorem exR_slot_1_0 :
    strategyASlot' 3 4 exREta 1 0 =
      {⟨1, ⟨0, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩, ⟨1, ⟨2, by decide⟩⟩} := by
  have hc : 0 < phiA 3 4 exREta 1 := by rw [exR_phiA_1]; decide
  rw [strategyASlot'_eq_strategyABlock 3 4 exREta 1 hc]
  exact exR_block_1_zero

private theorem exR_slot_2_0 :
    strategyASlot' 3 4 exREta 2 0 =
      {⟨2, ⟨0, by decide⟩⟩, ⟨2, ⟨1, by decide⟩⟩, ⟨2, ⟨2, by decide⟩⟩} := by
  have hc : 0 < phiA 3 4 exREta 2 := by rw [exR_phiA_2]; decide
  rw [strategyASlot'_eq_strategyABlock 3 4 exREta 2 hc]
  exact exR_block_2_zero

/-- Explicit user blocks `R_{0,0}`, `R_{0,1}`, `R_{0,2}`, `R_{0,3}`, `R_{2,0}`, padded slot
`S_{2,3} = ∅`, tail profile `{1, 2} ∈ M_0`, and served user cardinality `|T_{0,0,{1,2}}| = 9`. -/
theorem exR_blocks_and_slots :
    strategyABlock 3 4 exREta 0 ⟨0, by rw [phiA_apply, delta_apply, exREta_apply]; decide⟩ =
      {⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩, ⟨0, ⟨2, by decide⟩⟩} ∧
    strategyABlock 3 4 exREta 0 ⟨1, by rw [phiA_apply, delta_apply, exREta_apply]; decide⟩ =
      {⟨0, ⟨1, by decide⟩⟩, ⟨0, ⟨2, by decide⟩⟩, ⟨0, ⟨3, by decide⟩⟩} ∧
    strategyABlock 3 4 exREta 0 ⟨2, by rw [phiA_apply, delta_apply, exREta_apply]; decide⟩ =
      {⟨0, ⟨2, by decide⟩⟩, ⟨0, ⟨3, by decide⟩⟩, ⟨0, ⟨0, by decide⟩⟩} ∧
    strategyABlock 3 4 exREta 0 ⟨3, by rw [phiA_apply, delta_apply, exREta_apply]; decide⟩ =
      {⟨0, ⟨3, by decide⟩⟩, ⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩} ∧
    strategyABlock 3 4 exREta 2 ⟨0, by rw [phiA_apply, delta_apply, exREta_apply]; decide⟩ =
      {⟨2, ⟨0, by decide⟩⟩, ⟨2, ⟨1, by decide⟩⟩, ⟨2, ⟨2, by decide⟩⟩} ∧
    strategyASlot 3 4 exREta 2 3 = ∅ ∧
    ({1, 2} : Finset (Fin 3)) ∈ strategyATailProfiles 3 0 ∧
    (strategyAServedUsers 3 4 exREta 0 0 {1, 2}).card = 9 := by
  have hs23 : strategyASlot 3 4 exREta 2 3 = ∅ := by
    rw [strategyASlot_apply]
    exact strategyASlot'_eq_empty 3 4 exREta 2 (by rw [exR_phiA_2]; decide)
  have hM : ({1, 2} : Finset (Fin 3)) ∈ strategyATailProfiles 3 0 := by
    rw [mem_strategyATailProfiles_iff]
    refine ⟨?_, by decide⟩
    intro p hp
    rw [mem_tailProfiles_iff]
    fin_cases p <;> simp at hp ⊢
  have hcard : (strategyAServedUsers 3 4 exREta 0 0 {1, 2}).card = 9 := by
    have hT :
        strategyAServedUsers 3 4 exREta 0 0 {1, 2} =
          strategyASlot' 3 4 exREta 0 0 ∪
            (strategyASlot' 3 4 exREta 1 0 ∪ strategyASlot' 3 4 exREta 2 0) := by
      rw [strategyAServedUsers_def, strategyAProfileGroup_def,
        Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
    rw [hT, exR_slot_0_0, exR_slot_1_0, exR_slot_2_0]
    decide
  exact ⟨exR_block_0_eq 0 _ (by decide) (by decide) (by decide) rfl rfl rfl,
    exR_block_0_eq 1 _ (by decide) (by decide) (by decide) rfl rfl rfl,
    exR_block_0_eq 2 _ (by decide) (by decide) (by decide) rfl rfl rfl,
    exR_block_0_eq 3 _ (by decide) (by decide) (by decide) rfl rfl rfl,
    exR_block_2_zero, hs23, hM, hcard⟩

private theorem exR_fin3_cases (p : Fin 3) : p = 0 ∨ p = 1 ∨ p = 2 := by
  fin_cases p <;> simp

private theorem exR_coord_sum_eq_zero {s : Finset (User exREta)} {c : User exREta → ℂ}
    (hsum : ∑ u ∈ s, c u • exRChannel u = 0) (i : Fin 6) :
    ∑ u ∈ s, c u * (exRChannel u) i = 0 := by
  have h := congrArg (fun x : EuclideanSpace ℂ (Fin 6) ↦ x i) hsum
  simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using h

private theorem exR_user_eq_of_snd {v w : User exREta} (hp : w.1 = v.1) (hs : w.2.1 = v.2.1) :
    w = v := by
  rcases v with ⟨vp, vj⟩
  rcases w with ⟨wp, wj⟩
  simp only at hp hs
  subst hp
  exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr hs)

private theorem exR_coeff_zero_of_missing_profile {s : Finset (User exREta)}
    {c : User exREta → ℂ} (hsub : ∀ u ∈ s, u.2.1 < 3)
    (hmiss : (∀ v ∈ s, v.1 ≠ 0) ∨ (∀ v ∈ s, v.1 ≠ 1) ∨ (∀ v ∈ s, v.1 ≠ 2))
    (hsum : ∑ u ∈ s, c u • exRChannel u = 0) :
    ∀ u ∈ s, c u = 0 := by
  have eval := exR_coord_sum_eq_zero hsum
  have elim0 : ∀ (hno2 : ∀ w ∈ s, w.1 ≠ 2), ∀ v ∈ s, v.1 = 0 → c v = 0 := by
    intro hno2 v hv hv1
    have hvlt := hsub v hv
    have hi := eval ⟨v.2.1, by omega⟩
    rw [Finset.sum_eq_single v] at hi
    · simpa [exRChannel_coord hvlt, hv1] using hi
    · intro w hw hne
      have hwlt := hsub w hw
      rcases exR_fin3_cases w.1 with hw0 | hw1 | hw2
      · have hne2 : v.2.1 ≠ w.2.1 := fun heq ↦
          hne (exR_user_eq_of_snd (hw0.trans hv1.symm) heq.symm)
        simp [exRChannel_coord hwlt, hw0, hne2]
      · have hne3 : v.2.1 ≠ w.2.1 + 3 := by omega
        simp [exRChannel_coord hwlt, hw1, hne3]
      · exact False.elim (hno2 w hw hw2)
    · intro hnot; exact False.elim (hnot hv)
  have elim1 : ∀ (hno2 : ∀ w ∈ s, w.1 ≠ 2), ∀ v ∈ s, v.1 = 1 → c v = 0 := by
    intro hno2 v hv hv1
    have hvlt := hsub v hv
    have hi := eval ⟨v.2.1 + 3, by omega⟩
    rw [Finset.sum_eq_single v] at hi
    · simpa [exRChannel_coord hvlt, hv1] using hi
    · intro w hw hne
      have hwlt := hsub w hw
      rcases exR_fin3_cases w.1 with hw0 | hw1 | hw2
      · have hne3 : v.2.1 + 3 ≠ w.2.1 := by omega
        simp [exRChannel_coord hwlt, hw0, hne3]
      · have hne2 : v.2.1 ≠ w.2.1 := fun heq ↦
          hne (exR_user_eq_of_snd (hw1.trans hv1.symm) heq.symm)
        simp [exRChannel_coord hwlt, hw1, hne2]
      · exact False.elim (hno2 w hw hw2)
    · intro hnot; exact False.elim (hnot hv)
  rcases hmiss with hno0 | hno1 | hno2
  · have h2 : ∀ v ∈ s, v.1 = 2 → c v = 0 := by
      intro v hv hv2
      have hvlt := hsub v hv
      have hi := eval ⟨v.2.1, by omega⟩
      rw [Finset.sum_eq_single v] at hi
      · have hself : (exRChannel v) ⟨v.2.1, by omega⟩ = 1 := by
          simp [exRChannel_coord hvlt, hv2]
        rw [hself, mul_one] at hi
        exact hi
      · intro w hw hne
        have hwlt := hsub w hw
        rcases exR_fin3_cases w.1 with hw0 | hw1 | hw2
        · exact False.elim (hno0 w hw hw0)
        · have hne3 : v.2.1 ≠ w.2.1 + 3 := by omega
          simp [exRChannel_coord hwlt, hw1, hne3]
        · have hne_snd : v.2.1 ≠ w.2.1 := fun heq ↦
            hne (exR_user_eq_of_snd (hw2.trans hv2.symm) heq.symm)
          have hne3 : v.2.1 ≠ w.2.1 + 3 := by omega
          simp [exRChannel_coord hwlt, hw2, hne_snd, hne3]
      · intro hnot; exact False.elim (hnot hv)
    intro u hu
    rcases exR_fin3_cases u.1 with hu0 | hu1 | hu2
    · exact False.elim (hno0 u hu hu0)
    · have hult := hsub u hu
      have hi := eval ⟨u.2.1 + 3, by omega⟩
      rw [Finset.sum_eq_single u] at hi
      · simpa [exRChannel_coord hult, hu1] using hi
      · intro w hw hne
        have hwlt := hsub w hw
        rcases exR_fin3_cases w.1 with hw0 | hw1 | hw2
        · exact False.elim (hno0 w hw hw0)
        · have hne2 : u.2.1 ≠ w.2.1 := fun heq ↦
            hne (exR_user_eq_of_snd (hw1.trans hu1.symm) heq.symm)
          simp [exRChannel_coord hwlt, hw1, hne2]
        · rw [h2 w hw hw2, zero_mul]
      · intro hnot; exact False.elim (hnot hu)
    · exact h2 u hu hu2
  · have h2 : ∀ v ∈ s, v.1 = 2 → c v = 0 := by
      intro v hv hv2
      have hvlt := hsub v hv
      have hi := eval ⟨v.2.1 + 3, by omega⟩
      rw [Finset.sum_eq_single v] at hi
      · have hself : (exRChannel v) ⟨v.2.1 + 3, by omega⟩ = 1 := by
          simp [exRChannel_coord hvlt, hv2]
        rw [hself, mul_one] at hi
        exact hi
      · intro w hw hne
        have hwlt := hsub w hw
        rcases exR_fin3_cases w.1 with hw0 | hw1 | hw2
        · have hne3 : v.2.1 + 3 ≠ w.2.1 := by omega
          simp [exRChannel_coord hwlt, hw0, hne3]
        · exact False.elim (hno1 w hw hw1)
        · have hne_fst : v.2.1 + 3 ≠ w.2.1 := by omega
          have hne_snd : v.2.1 ≠ w.2.1 := fun heq ↦
            hne (exR_user_eq_of_snd (hw2.trans hv2.symm) heq.symm)
          simp [exRChannel_coord hwlt, hw2, hne_fst, hne_snd]
      · intro hnot; exact False.elim (hnot hv)
    intro u hu
    rcases exR_fin3_cases u.1 with hu0 | hu1 | hu2
    · have hult := hsub u hu
      have hi := eval ⟨u.2.1, by omega⟩
      rw [Finset.sum_eq_single u] at hi
      · simpa [exRChannel_coord hult, hu0] using hi
      · intro w hw hne
        have hwlt := hsub w hw
        rcases exR_fin3_cases w.1 with hw0 | hw1 | hw2
        · have hne2 : u.2.1 ≠ w.2.1 := fun heq ↦
            hne (exR_user_eq_of_snd (hw0.trans hu0.symm) heq.symm)
          simp [exRChannel_coord hwlt, hw0, hne2]
        · exact False.elim (hno1 w hw hw1)
        · rw [h2 w hw hw2, zero_mul]
      · intro hnot; exact False.elim (hnot hu)
    · exact False.elim (hno1 u hu hu1)
    · exact h2 u hu hu2
  · intro u hu
    rcases exR_fin3_cases u.1 with hu0 | hu1 | hu2
    · exact elim0 hno2 u hu hu0
    · exact elim1 hno2 u hu hu1
    · exact False.elim (hno2 u hu hu2)

private theorem exR_linearIndepOn_of_missing {S : Finset (User exREta)}
    (hsub : ∀ u ∈ S, u.2.1 < 3)
    (hmiss : (∀ v ∈ S, v.1 ≠ 0) ∨ (∀ v ∈ S, v.1 ≠ 1) ∨ (∀ v ∈ S, v.1 ≠ 2)) :
    LinearIndepOn ℂ exRChannel (S : Set (User exREta)) := by
  rw [linearIndepOn_iff]
  intro l hl hsum
  rw [Finsupp.mem_supported] at hl
  have hl_mem : ∀ u ∈ l.support, u ∈ S := fun u hu ↦ hl (Finset.mem_coe.mpr hu)
  have hsub_l : ∀ u ∈ l.support, u.2.1 < 3 := fun u hu ↦ hsub u (hl_mem u hu)
  have hmiss_l : (∀ v ∈ l.support, v.1 ≠ 0) ∨ (∀ v ∈ l.support, v.1 ≠ 1) ∨
      (∀ v ∈ l.support, v.1 ≠ 2) := by
    rcases hmiss with h0 | h1 | h2
    · exact Or.inl (fun v hv ↦ h0 v (hl_mem v hv))
    · exact Or.inr (Or.inl (fun v hv ↦ h1 v (hl_mem v hv)))
    · exact Or.inr (Or.inr (fun v hv ↦ h2 v (hl_mem v hv)))
  have hsum_l : ∑ u ∈ l.support, l u • exRChannel u = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hsum
  have hzero := exR_coeff_zero_of_missing_profile hsub_l hmiss_l hsum_l
  ext u
  by_cases hu : u ∈ l.support
  · exact hzero u hu
  · exact Finsupp.notMem_support_iff.mp hu

private theorem exR_interference_bounds {Λ : Finset (Fin 3)}
    (hΛ : Λ ∈ (strategyAProfileGroup (0 : Fin 3) {1, 2}).powersetCard 1) :
    (∀ u ∈ strategyAInterferenceSet 3 4 exREta 0 0 {1, 2} Λ, u.2.1 < 3) ∧
    ((∀ v ∈ strategyAInterferenceSet 3 4 exREta 0 0 {1, 2} Λ, v.1 ≠ 0) ∨
     (∀ v ∈ strategyAInterferenceSet 3 4 exREta 0 0 {1, 2} Λ, v.1 ≠ 1) ∨
     (∀ v ∈ strategyAInterferenceSet 3 4 exREta 0 0 {1, 2} Λ, v.1 ≠ 2)) := by
  have hsub3 : ∀ u ∈ strategyAInterferenceSet 3 4 exREta 0 0 {1, 2} Λ, u.2.1 < 3 := by
    intro u hu
    rw [mem_strategyAInterferenceSet_iff] at hu
    have hslot := hu.2
    rcases exR_fin3_cases u.1 with hp | hp | hp
    · rw [hp, exR_slot_0_0] at hslot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hslot
      rcases hslot with h | h | h <;>
        have hv := congrArg (fun x : User exREta ↦ x.2.1) h <;> simp only at hv <;> omega
    · rw [hp, exR_slot_1_0] at hslot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hslot
      rcases hslot with h | h | h <;>
        have hv := congrArg (fun x : User exREta ↦ x.2.1) h <;> simp only at hv <;> omega
    · rw [hp, exR_slot_2_0] at hslot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hslot
      rcases hslot with h | h | h <;>
        have hv := congrArg (fun x : User exREta ↦ x.2.1) h <;> simp only at hv <;> omega
  rw [strategyAProfileGroup_def, Finset.mem_powersetCard] at hΛ
  rcases Finset.card_eq_one.mp hΛ.2 with ⟨a, rfl⟩
  refine ⟨hsub3, ?_⟩
  fin_cases a
  · refine Or.inl fun v hv ↦ ?_
    rw [mem_strategyAInterferenceSet_iff, Finset.mem_sdiff] at hv
    exact Finset.notMem_singleton.mp hv.1.2
  · refine Or.inr (Or.inl fun v hv ↦ ?_)
    rw [mem_strategyAInterferenceSet_iff, Finset.mem_sdiff] at hv
    exact Finset.notMem_singleton.mp hv.1.2
  · refine Or.inr (Or.inr fun v hv ↦ ?_)
    rw [mem_strategyAInterferenceSet_iff, Finset.mem_sdiff] at hv
    exact Finset.notMem_singleton.mp hv.1.2

/-- Linear independence of `exRChannel` on every active interference set `G_{0,0,{1,2},Λ}` for
`Λ ∈ {{0}, {1}, {2}}` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem exR_linearIndepOn :
    ∀ Λ ∈ (strategyAProfileGroup (0 : Fin 3) {1, 2}).powersetCard 1,
      LinearIndepOn ℂ exRChannel
        (strategyAInterferenceSet 3 4 exREta 0 0 {1, 2} Λ : Set (User exREta)) := by
  intro Λ hΛ
  have hb := exR_interference_bounds hΛ
  exact exR_linearIndepOn_of_missing hb.1 hb.2

/-- Interference-free Strategy A decoding across all 9 users in `T_{0,0,{1,2}}`, explicit
simplification at `u₀ = (0, 0)` to `sym u₀ {1} + sym u₀ {2}`, and zero-forcing biorthogonality
on `G_{0,0,{1,2},{2}}`. -/
theorem exR_decoding (sym : User exREta → Finset (Fin 3) → ℂ) :
    (∀ u ∈ strategyAServedUsers 3 4 exREta 0 0 {1, 2},
      inner ℂ (exRChannel u) (strategyASignal 3 4 1 exREta exRChannel sym 0 0 {1, 2}) -
          strategyACachedSum 3 4 1 exREta exRChannel sym 0 0 {1, 2} u =
        ∑ Λ ∈ ((strategyAProfileGroup (0 : Fin 3) {1, 2}).erase u.1).powersetCard 1,
          sym u Λ) ∧
    (inner ℂ (exRChannel ⟨0, ⟨0, by decide⟩⟩)
        (strategyASignal 3 4 1 exREta exRChannel sym 0 0 {1, 2}) -
      strategyACachedSum 3 4 1 exREta exRChannel sym 0 0 {1, 2} ⟨0, ⟨0, by decide⟩⟩ =
      sym ⟨0, ⟨0, by decide⟩⟩ {1} + sym ⟨0, ⟨0, by decide⟩⟩ {2}) ∧
    inner ℂ (exRChannel ⟨0, ⟨0, by decide⟩⟩)
      (zfPrecoder exRChannel
        (strategyAInterferenceSet 3 4 exREta 0 0 {1, 2} {2}) ⟨0, ⟨0, by decide⟩⟩) = 1 ∧
    inner ℂ (exRChannel ⟨0, ⟨1, by decide⟩⟩)
      (zfPrecoder exRChannel
        (strategyAInterferenceSet 3 4 exREta 0 0 {1, 2} {2}) ⟨0, ⟨0, by decide⟩⟩) = 0 := by
  have hdec :
      ∀ u ∈ strategyAServedUsers 3 4 exREta 0 0 {1, 2},
        inner ℂ (exRChannel u) (strategyASignal 3 4 1 exREta exRChannel sym 0 0 {1, 2}) -
            strategyACachedSum 3 4 1 exREta exRChannel sym 0 0 {1, 2} u =
          ∑ Λ ∈ ((strategyAProfileGroup (0 : Fin 3) {1, 2}).erase u.1).powersetCard 1,
            sym u Λ := by
    intro u hu
    rw [mem_strategyAServedUsers_iff] at hu
    exact strategyA_received_signal_eq 3 4 1 exREta exRChannel sym 0 0 {1, 2} u
      hu.1 hu.2 exR_linearIndepOn
  let u₀ : User exREta := ⟨0, ⟨0, by decide⟩⟩
  let u₁ : User exREta := ⟨0, ⟨1, by decide⟩⟩
  have hu₀_slot : u₀ ∈ strategyASlot' 3 4 exREta 0 0 := by
    rw [exR_slot_0_0]
    exact Finset.mem_insert_self _ _
  have hu₁_slot : u₁ ∈ strategyASlot' 3 4 exREta 0 0 := by
    rw [exR_slot_0_0]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hu₀_served : u₀ ∈ strategyAServedUsers 3 4 exREta 0 0 {1, 2} := by
    rw [mem_strategyAServedUsers_iff]
    exact ⟨by rw [strategyAProfileGroup_def]; decide, hu₀_slot⟩
  have hu₀_eq :
      inner ℂ (exRChannel u₀) (strategyASignal 3 4 1 exREta exRChannel sym 0 0 {1, 2}) -
          strategyACachedSum 3 4 1 exREta exRChannel sym 0 0 {1, 2} u₀ =
        sym u₀ {1} + sym u₀ {2} := by
    have h1 := hdec u₀ hu₀_served
    have hpow :
        ((strategyAProfileGroup (0 : Fin 3) {1, 2}).erase u₀.1).powersetCard 1 =
          ({{1}, {2}} : Finset (Finset (Fin 3))) := by
      rw [strategyAProfileGroup_def]
      decide
    rw [hpow, Finset.sum_pair (by decide)] at h1
    exact h1
  have hΛ₂ :
      ({2} : Finset (Fin 3)) ∈ (strategyAProfileGroup (0 : Fin 3) {1, 2}).powersetCard 1 := by
    rw [strategyAProfileGroup_def]
    decide
  have hlin₂ := exR_linearIndepOn {2} hΛ₂
  have hu₀_mem : u₀ ∈ strategyAInterferenceSet 3 4 exREta 0 0 {1, 2} {2} := by
    rw [mem_strategyAInterferenceSet_iff]
    exact ⟨by rw [strategyAProfileGroup_def]; decide, hu₀_slot⟩
  have hu₁_mem : u₁ ∈ strategyAInterferenceSet 3 4 exREta 0 0 {1, 2} {2} := by
    rw [mem_strategyAInterferenceSet_iff]
    exact ⟨by rw [strategyAProfileGroup_def]; decide, hu₁_slot⟩
  have hne : u₁ ≠ u₀ := by
    intro h
    have hv := congrArg (fun u : User exREta ↦ u.2.1) h
    simp [u₀, u₁] at hv
  exact ⟨hdec, hu₀_eq, inner_zfPrecoder_self hlin₂ hu₀_mem,
    inner_zfPrecoder_ne hlin₂ hu₀_mem hu₁_mem hne⟩

end StrategyAExample

end

end Papers.arxiv_2304_11623
