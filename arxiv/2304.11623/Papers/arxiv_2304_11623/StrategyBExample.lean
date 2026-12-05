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

public import Papers.arxiv_2304_11623.StrategyBDoF

/-!
# Worked Example for Transmission Strategy B

Concrete instantiation and verification of the worked example for Transmission Strategy B
(`P = 3`, `t = 1`, `γ = 1/3`, `α = 6`, `β = η̂ = 4`, `θ = 2`, `Q = 3`, `ν₁ = 1`, `ν₂ = 2`,
`α' = 10`, profile sizes `η = ![5, 4, 3]`) on canonical channels in `EuclideanSpace ℂ (Fin 6)`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2304_11623.exYEta`, `exYEta_def`, `exYEta_antitone`: profile sizes
  `![5, 4, 3]` and antitonicity proof.
- `Papers.arxiv_2304_11623.exYChannels`, `exYChannels_def`: channel assignment in
  `EuclideanSpace ℂ (Fin 6)` using `EuclideanSpace.basisFun (Fin 6) ℂ`.
- `Papers.arxiv_2304_11623.strategyB_worked_example`: verification of Strategy B parameters,
  phantom user in `𝒴_3`, real-user set `ℰ_1^1`, profile set `ℬ`, transmission/slot/DoF counts
  (`N_M = 24`, `J_M = 220`, `J_U = 20`, `N_U = 20`, `DoF = 60 / 11`), subset selection `𝒞(n)`
  and `Θ_n`, active-user counts (`6` and `5`), and zero-forcing decoding across all three groups
  of served real users.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.11623v1`):
- Appendix `\label{exmp: Y}` (`lines 692–711`): `exYEta`, `exYChannels`,
  `strategyB_worked_example`.
-/

namespace Papers.arxiv_2304_11623

public section

section StrategyBExampleSetup

/-- Profile sizes for the Strategy B worked example (`P = 3`, `η₁ = 5`, `η₂ = 4`, `η₃ = 3`). -/
def exYEta : Fin 3 → ℕ := ![5, 4, 3]

/-- Definitional equation for `exYEta`. -/
theorem exYEta_def : exYEta = ![5, 4, 3] := by rfl

/-- Antitonicity of the worked-example profile sizes `exYEta`. -/
theorem exYEta_antitone : Antitone exYEta := by
  intro i j hij
  rw [exYEta_def]
  fin_cases i <;> fin_cases j <;> simp_all

/-- Explicit channel vectors in `ℂ^6` for the Strategy B worked example (`L = α = 6`):
`e 0, e 1` on the two selected profile-`0` users, and `e 2..e 5` on profile-`1` and profile-`2`
users so that every active user set `strategyBActiveUsers ... n` is linearly independent. -/
noncomputable def exYChannels (u : User exYEta) : EuclideanSpace ℂ (Fin 6) :=
  let e := EuclideanSpace.basisFun (Fin 6) ℂ
  if u.1 = 0 then
    if h : u.2.1 < 2 then e ⟨u.2.1, Nat.lt_trans h (by decide)⟩ else 0
  else
    e ⟨(u.2.1 + 2) % 6, Nat.mod_lt _ (by decide)⟩

/-- Definitional equation for `exYChannels`. -/
theorem exYChannels_def (u : User exYEta) :
    exYChannels u =
      let e := EuclideanSpace.basisFun (Fin 6) ℂ
      if u.1 = 0 then
        if h : u.2.1 < 2 then e ⟨u.2.1, Nat.lt_trans h (by decide)⟩ else 0
      else
        e ⟨(u.2.1 + 2) % 6, Nat.mod_lt _ (by decide)⟩ := by
  rfl

private theorem exY_delta_zero : delta 4 exYEta 0 = 4 := by
  rw [delta_apply, exYEta_def]
  decide

private theorem exY_delta_one : delta 4 exYEta 1 = 4 := by
  rw [delta_apply, exYEta_def]
  decide

private theorem exY_delta_two : delta 4 exYEta 2 = 3 := by
  rw [delta_apply, exYEta_def]
  decide

private theorem exY_ccCount : ccCount 4 exYEta = 11 := by
  rw [ccCount_def, Fin.sum_univ_three, exY_delta_zero, exY_delta_one, exY_delta_two]

private theorem exY_ucCount : ucCount 4 exYEta = 1 := by
  rw [ucCount_def, Fin.sum_univ_three, exY_delta_zero, exY_delta_one, exY_delta_two]
  rw [exYEta_def]
  decide

end StrategyBExampleSetup

section StrategyBExampleCounts

private theorem exY_phantom : strategyBY 4 exYEta 2 ⟨3, by decide⟩ = none := by
  rw [strategyBY_def]
  dsimp only
  split_ifs with h
  · rw [exY_delta_two] at h
    omega
  · rfl

private theorem exY_realUsers :
    strategyBERealUsers 4 2 exYEta 0 0 =
      ({⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩} : Finset (User exYEta)) := by
  ext u
  rw [mem_strategyBERealUsers_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi⟩
    rw [strategyBY_eq_some_iff] at hi
    rcases hi with ⟨hu1, hu2, _⟩
    cases u with
    | mk p j =>
      dsimp only at hu1 hu2
      subst hu1
      have hj_eq : ∀ k : ℕ, j.1 = k → (h : k < exYEta 0) →
          (⟨0, j⟩ : User exYEta) = ⟨0, ⟨k, h⟩⟩ := by
        intro k hk h
        exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr hk)
      fin_cases i
      · left
        exact hj_eq 0 hu2 (by decide)
      · right
        exact hj_eq 1 hu2 (by decide)
  · rintro (rfl | rfl)
    · refine ⟨0, ?_⟩
      rw [strategyBY_eq_some_iff]
      exact ⟨rfl, rfl, by rw [exY_delta_zero]; decide⟩
    · refine ⟨1, ?_⟩
      rw [strategyBY_eq_some_iff]
      exact ⟨rfl, rfl, by rw [exY_delta_zero]; decide⟩

private theorem exY_theta : theta 6 4 = 2 := by
  rw [theta_apply]

private theorem exY_nu1 : nu1 3 1 = 1 := by
  rw [nu1_apply]
  decide

private theorem exY_nu2 : nu2 3 1 = 2 := by
  rw [nu2_apply]
  decide

private theorem exY_BB :
    strategyBB (0 : Fin 3) 0 ({1} : Finset (Fin 2)) = ({1, 2} : Finset (Fin 3)) := by
  have h0 : skipProfile (0 : Fin 3) 0 = 1 := by
    rw [skipProfile_def]
    decide
  have h1 : skipProfile (0 : Fin 3) 1 = 2 := by
    rw [skipProfile_def]
    decide
  rw [strategyBB_def, h0, Finset.image_singleton, h1]

private theorem exY_NM : strategyBNM 3 1 4 6 exYEta = 24 := by
  have heta : ∀ p : Fin 3, 0 < exYEta p := by
    intro p
    rw [exYEta_def]
    fin_cases p <;> decide
  rw [strategyBNM_eq_of_forall_pos (by decide) (by decide) (by decide) exYEta heta, exY_nu2]
  decide

private theorem exY_JM : strategyBJM 3 1 4 6 exYEta = 220 := by
  rw [strategyBJM_def, exY_ccCount, exY_nu2]
  decide

private theorem exY_alphaPrime : strategyBAlphaPrime 3 3 1 4 6 = 10 := by
  rw [strategyBAlphaPrime_def, exY_nu1]
  decide

private theorem exY_JU : strategyBJU 3 1 4 6 exYEta = 20 := by
  rw [strategyBJU_eq_natCast (P := 3) (t := 1) (by decide) (by decide),
    exY_ucCount, exY_alphaPrime]
  norm_num

private theorem exY_NU : strategyBNU 3 1 4 6 exYEta = 20 := by
  rw [strategyBNU_def, exY_JU, exY_ucCount]
  norm_num

private theorem exY_DoFSlot : strategyBDoFSlot 3 1 4 6 exYEta = (60 : ℝ) / 11 := by
  rw [strategyBDoFSlot_def, exY_JM, exY_JU, exY_NM, exY_NU]
  norm_num

private theorem exY_DoFRate : strategyBDoFRate 3 1 4 6 exYEta = (60 : ℝ) / 11 := by
  rw [strategyBDoFRate_eq_slot_of_eq 3 1 4 6 exYEta (Or.inr exY_nu1), exY_DoFSlot]

end StrategyBExampleCounts

section StrategyBExampleDecoding

private theorem exY_fin_nu2_cases {n₁ n₂ : Fin (nu2 3 1)} (hne : n₁ ≠ n₂)
    (n : Fin (nu2 3 1)) : n = n₁ ∨ n = n₂ := by
  have hn : n.1 < 2 := exY_nu2 ▸ n.2
  have hn1 : n₁.1 < 2 := exY_nu2 ▸ n₁.2
  have hn2 : n₂.1 < 2 := exY_nu2 ▸ n₂.2
  have hne' : n₁.1 ≠ n₂.1 := fun heq ↦ hne (Fin.ext heq)
  rcases (by omega : n.1 = n₁.1 ∨ n.1 = n₂.1) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem exY_linearIndepOn_of_inj {S : Finset (User exYEta)}
    {idx : User exYEta → Fin 6}
    (hidx_eq : ∀ u ∈ S, exYChannels u = EuclideanSpace.basisFun (Fin 6) ℂ (idx u))
    (hidx_inj : (S : Set (User exYEta)).InjOn idx) :
    LinearIndepOn ℂ exYChannels (S : Set (User exYEta)) := by
  have hli : LinearIndependent ℂ (fun i : Fin 6 ↦ EuclideanSpace.basisFun (Fin 6) ℂ i) :=
    (EuclideanSpace.basisFun (Fin 6) ℂ).toBasis.linearIndependent
  let f : ↥(S : Set (User exYEta)) → Fin 6 := fun x ↦ idx x.1
  have hf : Function.Injective f := fun a b hab ↦ Subtype.ext (hidx_inj a.2 b.2 hab)
  have hcomp :
      LinearIndepOn ℂ (fun u ↦ EuclideanSpace.basisFun (Fin 6) ℂ (idx u))
        (S : Set (User exYEta)) :=
    hli.comp f hf
  exact hcomp.congr fun u hu ↦ (hidx_eq u hu).symm

private theorem exY_mem_ccProfile_one_iff (u : User exYEta) :
    u ∈ ccProfileUsers 4 exYEta 1 ↔
      u = ⟨1, ⟨0, by decide⟩⟩ ∨ u = ⟨1, ⟨1, by decide⟩⟩ ∨
      u = ⟨1, ⟨2, by decide⟩⟩ ∨ u = ⟨1, ⟨3, by decide⟩⟩ := by
  rw [mem_ccProfileUsers_iff, exY_delta_one]
  constructor
  · rintro ⟨hu1, hu2⟩
    cases u with
    | mk p j =>
      dsimp only at hu1 hu2
      subst hu1
      have hj_eq : ∀ k : ℕ, j.1 = k → (h : k < exYEta 1) →
          (⟨1, j⟩ : User exYEta) = ⟨1, ⟨k, h⟩⟩ := by
        intro k hk h
        exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr hk)
      rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3) with
        h | h | h | h
      · exact Or.inl (hj_eq 0 h (by decide))
      · exact Or.inr (Or.inl (hj_eq 1 h (by decide)))
      · exact Or.inr (Or.inr (Or.inl (hj_eq 2 h (by decide))))
      · exact Or.inr (Or.inr (Or.inr (hj_eq 3 h (by decide))))
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, by decide⟩

private theorem exY_mem_ccProfile_two_iff (u : User exYEta) :
    u ∈ ccProfileUsers 4 exYEta 2 ↔
      u = ⟨2, ⟨0, by decide⟩⟩ ∨ u = ⟨2, ⟨1, by decide⟩⟩ ∨ u = ⟨2, ⟨2, by decide⟩⟩ := by
  rw [mem_ccProfileUsers_iff, exY_delta_two]
  constructor
  · rintro ⟨hu1, hu2⟩
    cases u with
    | mk p j =>
      dsimp only at hu1 hu2
      subst hu1
      have hj_eq : ∀ k : ℕ, j.1 = k → (h : k < exYEta 2) →
          (⟨2, j⟩ : User exYEta) = ⟨2, ⟨k, h⟩⟩ := by
        intro k hk h
        exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr hk)
      rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h | h | h
      · exact Or.inl (hj_eq 0 h (by decide))
      · exact Or.inr (Or.inl (hj_eq 1 h (by decide)))
      · exact Or.inr (Or.inr (hj_eq 2 h (by decide)))
  · rintro (rfl | rfl | rfl) <;> exact ⟨rfl, by decide⟩

private theorem exY_activeUsers_n1 {n₁ : Fin (nu2 3 1)}
    (hn₁ : strategyBC 3 1 ({1, 2} : Finset (Fin 3)) n₁ = {1}) :
    strategyBActiveUsers 3 1 4 2 exYEta 0 0 ({1, 2} : Finset (Fin 3)) n₁ =
      {⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩,
       ⟨1, ⟨0, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩,
       ⟨1, ⟨2, by decide⟩⟩, ⟨1, ⟨3, by decide⟩⟩} := by
  ext u
  rw [strategyBActiveUsers_def, Finset.mem_union, exY_realUsers, hn₁, Finset.mem_biUnion]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_left,
    exY_mem_ccProfile_one_iff]
  tauto

private theorem exY_activeUsers_n2 {n₂ : Fin (nu2 3 1)}
    (hn₂ : strategyBC 3 1 ({1, 2} : Finset (Fin 3)) n₂ = {2}) :
    strategyBActiveUsers 3 1 4 2 exYEta 0 0 ({1, 2} : Finset (Fin 3)) n₂ =
      {⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩,
       ⟨2, ⟨0, by decide⟩⟩, ⟨2, ⟨1, by decide⟩⟩, ⟨2, ⟨2, by decide⟩⟩} := by
  ext u
  rw [strategyBActiveUsers_def, Finset.mem_union, exY_realUsers, hn₂, Finset.mem_biUnion]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_left,
    exY_mem_ccProfile_two_iff]
  tauto

private theorem exY_sentUsers_n2 {n₁ n₂ : Fin (nu2 3 1)} (hne : n₁ ≠ n₂)
    (hn₂ : strategyBC 3 1 ({1, 2} : Finset (Fin 3)) n₂ = {2}) :
    strategyBSentUsers 3 1 4 2 (nu1 3 1) exYEta 0 0 n₁ ({1, 2} : Finset (Fin 3)) n₂ =
      ccProfileUsers 4 exYEta 2 := by
  have hkfalse : ¬ strategyBKShift (nu1 3 1) (nu2 3 1) n₁ n₂ = true := by
    have hn1 : n₁.1 < 2 := exY_nu2 ▸ n₁.2
    have hn2 : n₂.1 < 2 := exY_nu2 ▸ n₂.2
    have hne' : n₁.1 ≠ n₂.1 := fun heq ↦ hne (Fin.ext heq)
    rw [strategyBKShift_eq_true, exY_nu1]
    generalize n₁.1 = a at hn1 hne' ⊢
    generalize n₂.1 = b at hn2 hne' ⊢
    rw [exY_nu2]
    omega
  ext u
  rw [strategyBSentUsers_def, Finset.mem_union, hn₂, Finset.mem_biUnion]
  have hite :
      u ∉ (if strategyBKShift (nu1 3 1) (nu2 3 1) n₁ n₂ then
        strategyBERealUsers 4 2 exYEta 0 0 else ∅) := by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkfalse)]
    exact Finset.notMem_empty u
  simp only [hite, false_or, Finset.mem_singleton, exists_eq_left]

private theorem exY_linearIndepOn_all {n₁ n₂ : Fin (nu2 3 1)} (hne : n₁ ≠ n₂)
    (hn₁ : strategyBC 3 1 ({1, 2} : Finset (Fin 3)) n₁ = {1})
    (hn₂ : strategyBC 3 1 ({1, 2} : Finset (Fin 3)) n₂ = {2}) :
    ∀ n : Fin (nu2 3 1),
      LinearIndepOn ℂ exYChannels
        (strategyBActiveUsers 3 1 4 2 exYEta 0 0 ({1, 2} : Finset (Fin 3)) n :
          Set (User exYEta)) := by
  let idx : User exYEta → Fin 6 := fun u ↦
    if u.1 = 0 then
      ⟨u.2.1 % 2, Nat.lt_trans (Nat.mod_lt u.2.1 (by decide : 0 < 2)) (by decide : 2 < 6)⟩
    else ⟨(u.2.1 + 2) % 6, Nat.mod_lt (u.2.1 + 2) (by decide)⟩
  intro n
  rcases exY_fin_nu2_cases hne n with rfl | rfl
  · rw [exY_activeUsers_n1 hn₁]
    refine exY_linearIndepOn_of_inj (idx := idx) ?_ ?_
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [exYChannels_def, idx]
    · intro u₁ hu₁ u₂ hu₂ hEq
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
      rcases hu₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hu₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [idx] at hEq ⊢
  · rw [exY_activeUsers_n2 hn₂]
    refine exY_linearIndepOn_of_inj (idx := idx) ?_ ?_
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;>
        simp [exYChannels_def, idx]
    · intro u₁ hu₁ u₂ hu₂ hEq
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
      rcases hu₁ with rfl | rfl | rfl | rfl | rfl <;>
        rcases hu₂ with rfl | rfl | rfl | rfl | rfl <;>
        simp [idx] at hEq ⊢

private theorem exY_decode_real (W : Finset (Fin 3) → User exYEta → ℂ)
    {n₁ : Fin (nu2 3 1)}
    (hTh1 : strategyBTheta 3 1 ({1, 2} : Finset (Fin 3)) n₁ = {2})
    (hlin : ∀ n : Fin (nu2 3 1),
      LinearIndepOn ℂ exYChannels
        (strategyBActiveUsers 3 1 4 2 exYEta 0 0 ({1, 2} : Finset (Fin 3)) n :
          Set (User exYEta)))
    {u : User exYEta} (hu : u ∈ strategyBERealUsers 4 2 exYEta 0 0) :
    inner ℂ (exYChannels u)
        (strategyBSignal 3 1 4 2 exYEta 0 0 n₁ ({1, 2} : Finset (Fin 3))
          exYChannels W) = W {2} u := by
  have hBcard : ({1, 2} : Finset (Fin 3)).card = 3 - 1 := by decide
  have hrB : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hdec := strategyB_received_signal_eq (Q := 3) (t := 1) (etaHat := 4) (theta := 2)
    (by decide) exYEta 0 0 n₁ hBcard hrB exYChannels W hlin (Or.inl hu)
  have hcache0 :
      (Finset.univ.filter fun n : Fin (nu2 3 1) ↦
        strategyBTheta 3 1 ({1, 2} : Finset (Fin 3)) n ∈ cacheSet 1 u.1) = ∅ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rw [strategyBERealUsers_fst_eq hu, strategyBTheta_mem_cacheSet_iff (by decide) hBcard]
    intro h
    exact hrB h.1
  have hsent_eq :
      (Finset.univ.filter fun n : Fin (nu2 3 1) ↦
        u ∈ strategyBSentUsers 3 1 4 2 (nu1 3 1) exYEta 0 0 n₁
          ({1, 2} : Finset (Fin 3)) n) = {n₁} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      mem_strategyBSentUsers_of_real hrB hBcard hu, strategyBKShift_eq_true,
      exY_nu1, exY_nu2]
    have hn : n.1 < 2 := exY_nu2 ▸ n.2
    have hn1 : n₁.1 < 2 := exY_nu2 ▸ n₁.2
    constructor
    · intro h
      exact Fin.ext (by omega)
    · intro h
      subst h
      omega
  have hrec := hdec.1
  rw [hcache0, Finset.sum_empty, sub_zero, hsent_eq, Finset.sum_singleton, hTh1] at hrec
  exact hrec

private theorem exY_decode_profile1 (W : Finset (Fin 3) → User exYEta → ℂ)
    {n₁ n₂ : Fin (nu2 3 1)} (hne : n₁ ≠ n₂)
    (hn₁ : strategyBC 3 1 ({1, 2} : Finset (Fin 3)) n₁ = {1})
    (hTh1 : strategyBTheta 3 1 ({1, 2} : Finset (Fin 3)) n₁ = {2})
    (hn₂ : strategyBC 3 1 ({1, 2} : Finset (Fin 3)) n₂ = {2})
    (hTh2 : strategyBTheta 3 1 ({1, 2} : Finset (Fin 3)) n₂ = {1})
    (hlin : ∀ n : Fin (nu2 3 1),
      LinearIndepOn ℂ exYChannels
        (strategyBActiveUsers 3 1 4 2 exYEta 0 0 ({1, 2} : Finset (Fin 3)) n :
          Set (User exYEta)))
    {u : User exYEta} (hu : u ∈ ccProfileUsers 4 exYEta 1) :
    inner ℂ (exYChannels u)
        (strategyBSignal 3 1 4 2 exYEta 0 0 n₁ ({1, 2} : Finset (Fin 3))
          exYChannels W) -
      ∑ k ∈ strategyBSentUsers 3 1 4 2 (nu1 3 1) exYEta 0 0 n₁
          ({1, 2} : Finset (Fin 3)) n₂,
        W {1} k *
          inner ℂ (exYChannels u)
            (zfPrecoder exYChannels
              (strategyBActiveUsers 3 1 4 2 exYEta 0 0 ({1, 2} : Finset (Fin 3)) n₂) k) =
      W {2} u := by
  have hBcard : ({1, 2} : Finset (Fin 3)).card = 3 - 1 := by decide
  have hrB : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hu1 : u.1 = 1 := ((mem_ccProfileUsers_iff 4 exYEta 1 u).mp hu).1
  have hu_cc : u ∈ ccUserSet 4 exYEta := by
    rw [ccUserSet_def, Finset.mem_biUnion]
    exact ⟨1, Finset.mem_univ 1, hu⟩
  have huB : u.1 ∈ ({1, 2} : Finset (Fin 3)) := by rw [hu1]; decide
  have hdec := strategyB_received_signal_eq (Q := 3) (t := 1) (etaHat := 4) (theta := 2)
    (by decide) exYEta 0 0 n₁ hBcard hrB exYChannels W hlin (Or.inr ⟨hu_cc, huB⟩)
  have hcache_eq :
      (Finset.univ.filter fun n : Fin (nu2 3 1) ↦
        strategyBTheta 3 1 ({1, 2} : Finset (Fin 3)) n ∈ cacheSet 1 u.1) = {n₂} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hu1,
      mem_cacheSet_iff]
    rcases exY_fin_nu2_cases hne n with rfl | rfl
    · rw [hTh1]
      exact ⟨fun h ↦ absurd h.2 (by decide), fun h ↦ absurd h hne⟩
    · rw [hTh2]
      exact ⟨fun _ ↦ rfl, fun _ ↦ by decide⟩
  have hsent_eq :
      (Finset.univ.filter fun n : Fin (nu2 3 1) ↦
        u ∈ strategyBSentUsers 3 1 4 2 (nu1 3 1) exYEta 0 0 n₁
          ({1, 2} : Finset (Fin 3)) n) = {n₁} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      mem_strategyBSentUsers_of_cc hrB hu_cc huB n, hu1]
    rcases exY_fin_nu2_cases hne n with rfl | rfl
    · rw [hn₁]
      exact ⟨fun _ ↦ rfl, fun _ ↦ by decide⟩
    · rw [hn₂]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hne.symm⟩
  have hrec := hdec.1
  rw [hcache_eq, Finset.sum_singleton, hTh2, hsent_eq, Finset.sum_singleton, hTh1] at hrec
  exact hrec

private theorem exY_decode_profile2 (W : Finset (Fin 3) → User exYEta → ℂ)
    {n₁ n₂ : Fin (nu2 3 1)} (hne : n₁ ≠ n₂)
    (hn₁ : strategyBC 3 1 ({1, 2} : Finset (Fin 3)) n₁ = {1})
    (hTh1 : strategyBTheta 3 1 ({1, 2} : Finset (Fin 3)) n₁ = {2})
    (hn₂ : strategyBC 3 1 ({1, 2} : Finset (Fin 3)) n₂ = {2})
    (hTh2 : strategyBTheta 3 1 ({1, 2} : Finset (Fin 3)) n₂ = {1})
    (hlin : ∀ n : Fin (nu2 3 1),
      LinearIndepOn ℂ exYChannels
        (strategyBActiveUsers 3 1 4 2 exYEta 0 0 ({1, 2} : Finset (Fin 3)) n :
          Set (User exYEta)))
    {u : User exYEta} (hu : u ∈ ccProfileUsers 4 exYEta 2) :
    inner ℂ (exYChannels u)
        (strategyBSignal 3 1 4 2 exYEta 0 0 n₁ ({1, 2} : Finset (Fin 3))
          exYChannels W) -
      ∑ k ∈ strategyBSentUsers 3 1 4 2 (nu1 3 1) exYEta 0 0 n₁
          ({1, 2} : Finset (Fin 3)) n₁,
        W {2} k *
          inner ℂ (exYChannels u)
            (zfPrecoder exYChannels
              (strategyBActiveUsers 3 1 4 2 exYEta 0 0 ({1, 2} : Finset (Fin 3)) n₁) k) =
      W {1} u := by
  have hBcard : ({1, 2} : Finset (Fin 3)).card = 3 - 1 := by decide
  have hrB : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hu2 : u.1 = 2 := ((mem_ccProfileUsers_iff 4 exYEta 2 u).mp hu).1
  have hu_cc : u ∈ ccUserSet 4 exYEta := by
    rw [ccUserSet_def, Finset.mem_biUnion]
    exact ⟨2, Finset.mem_univ 2, hu⟩
  have huB : u.1 ∈ ({1, 2} : Finset (Fin 3)) := by rw [hu2]; decide
  have hdec := strategyB_received_signal_eq (Q := 3) (t := 1) (etaHat := 4) (theta := 2)
    (by decide) exYEta 0 0 n₁ hBcard hrB exYChannels W hlin (Or.inr ⟨hu_cc, huB⟩)
  have hcache_eq :
      (Finset.univ.filter fun n : Fin (nu2 3 1) ↦
        strategyBTheta 3 1 ({1, 2} : Finset (Fin 3)) n ∈ cacheSet 1 u.1) = {n₁} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hu2,
      mem_cacheSet_iff]
    rcases exY_fin_nu2_cases hne n with rfl | rfl
    · rw [hTh1]
      exact ⟨fun _ ↦ rfl, fun _ ↦ by decide⟩
    · rw [hTh2]
      exact ⟨fun h ↦ absurd h.2 (by decide), fun h ↦ absurd h hne.symm⟩
  have hsent_eq :
      (Finset.univ.filter fun n : Fin (nu2 3 1) ↦
        u ∈ strategyBSentUsers 3 1 4 2 (nu1 3 1) exYEta 0 0 n₁
          ({1, 2} : Finset (Fin 3)) n) = {n₂} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      mem_strategyBSentUsers_of_cc hrB hu_cc huB n, hu2]
    rcases exY_fin_nu2_cases hne n with rfl | rfl
    · rw [hn₁]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hne⟩
    · rw [hn₂]
      exact ⟨fun _ ↦ rfl, fun _ ↦ by decide⟩
  have hrec := hdec.1
  rw [hcache_eq, Finset.sum_singleton, hTh1, hsent_eq, Finset.sum_singleton, hTh2] at hrec
  exact hrec

/-- Worked example verifying Strategy B parameters, phantom user `f*` in `𝒴_3`, real-user set
`ℰ_1^1`, profile set `ℬ`, transmission and DoF counts (`N_M = 24`, `J_M = 220`, `J_U = 20`,
`N_U = 20`, `DoF = 60 / 11`), active-user cardinalities (`6` and `5`), and zero-forcing decoding
for all three groups of served real users on `EuclideanSpace ℂ (Fin 6)`. -/
theorem strategyB_worked_example (W : Finset (Fin 3) → User exYEta → ℂ) :
    theta 6 4 = 2 ∧
    nu1 3 1 = 1 ∧
    nu2 3 1 = 2 ∧
    strategyBAlphaPrime 3 3 1 4 6 = 10 ∧
    strategyBY 4 exYEta 2 ⟨3, by decide⟩ = none ∧
    strategyBERealUsers 4 2 exYEta 0 0 =
      ({⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩} : Finset (User exYEta)) ∧
    strategyBB (0 : Fin 3) 0 ({1} : Finset (Fin 2)) = ({1, 2} : Finset (Fin 3)) ∧
    strategyBNM 3 1 4 6 exYEta = 24 ∧
    strategyBJM 3 1 4 6 exYEta = 220 ∧
    strategyBJU 3 1 4 6 exYEta = 20 ∧
    strategyBNU 3 1 4 6 exYEta = 20 ∧
    strategyBDoFSlot 3 1 4 6 exYEta = (60 : ℝ) / 11 ∧
    strategyBDoFRate 3 1 4 6 exYEta = (60 : ℝ) / 11 ∧
    ∃ n₁ n₂ : Fin (nu2 3 1), n₁ ≠ n₂ ∧
      strategyBC 3 1 ({1, 2} : Finset (Fin 3)) n₁ = {1} ∧
      strategyBTheta 3 1 ({1, 2} : Finset (Fin 3)) n₁ = {2} ∧
      strategyBC 3 1 ({1, 2} : Finset (Fin 3)) n₂ = {2} ∧
      strategyBTheta 3 1 ({1, 2} : Finset (Fin 3)) n₂ = {1} ∧
      (strategyBActiveUsers 3 1 4 2 exYEta 0 0 ({1, 2} : Finset (Fin 3)) n₁).card = 6 ∧
      (strategyBActiveUsers 3 1 4 2 exYEta 0 0 ({1, 2} : Finset (Fin 3)) n₂).card = 5 ∧
      strategyBSentUsers 3 1 4 2 (nu1 3 1) exYEta 0 0 n₁ ({1, 2} : Finset (Fin 3)) n₂ =
        ccProfileUsers 4 exYEta 2 ∧
      (∀ u ∈ strategyBERealUsers 4 2 exYEta 0 0,
        inner ℂ (exYChannels u)
          (strategyBSignal 3 1 4 2 exYEta 0 0 n₁ ({1, 2} : Finset (Fin 3))
            exYChannels W) = W {2} u) ∧
      (∀ u ∈ ccProfileUsers 4 exYEta 1,
        inner ℂ (exYChannels u)
            (strategyBSignal 3 1 4 2 exYEta 0 0 n₁ ({1, 2} : Finset (Fin 3))
              exYChannels W) -
          ∑ k ∈ strategyBSentUsers 3 1 4 2 (nu1 3 1) exYEta 0 0 n₁
              ({1, 2} : Finset (Fin 3)) n₂,
            W {1} k *
              inner ℂ (exYChannels u)
                (zfPrecoder exYChannels
                  (strategyBActiveUsers 3 1 4 2 exYEta 0 0
                    ({1, 2} : Finset (Fin 3)) n₂) k) =
          W {2} u) ∧
      (∀ u ∈ ccProfileUsers 4 exYEta 2,
        inner ℂ (exYChannels u)
            (strategyBSignal 3 1 4 2 exYEta 0 0 n₁ ({1, 2} : Finset (Fin 3))
              exYChannels W) -
          ∑ k ∈ strategyBSentUsers 3 1 4 2 (nu1 3 1) exYEta 0 0 n₁
              ({1, 2} : Finset (Fin 3)) n₁,
            W {2} k *
              inner ℂ (exYChannels u)
                (zfPrecoder exYChannels
                  (strategyBActiveUsers 3 1 4 2 exYEta 0 0
                    ({1, 2} : Finset (Fin 3)) n₁) k) =
          W {1} u) := by
  have hBcard : ({1, 2} : Finset (Fin 3)).card = 3 - 1 := by decide
  have hC1 : ({1} : Finset (Fin 3)) ∈ ({1, 2} : Finset (Fin 3)).powersetCard (3 - 1 - 1) := by
    decide
  have hC2 : ({2} : Finset (Fin 3)) ∈ ({1, 2} : Finset (Fin 3)).powersetCard (3 - 1 - 1) := by
    decide
  rcases (exists_strategyBC_eq hBcard hC1).exists with ⟨n₁, hn₁⟩
  rcases (exists_strategyBC_eq hBcard hC2).exists with ⟨n₂, hn₂⟩
  have hne : n₁ ≠ n₂ := by
    intro h
    rw [h, hn₂] at hn₁
    revert hn₁
    decide
  have hTh1 : strategyBTheta 3 1 ({1, 2} : Finset (Fin 3)) n₁ = {2} := by
    rw [strategyBTheta_def, hn₁]
    decide
  have hTh2 : strategyBTheta 3 1 ({1, 2} : Finset (Fin 3)) n₂ = {1} := by
    rw [strategyBTheta_def, hn₂]
    decide
  have hlin := exY_linearIndepOn_all hne hn₁ hn₂
  refine ⟨exY_theta, exY_nu1, exY_nu2, exY_alphaPrime, exY_phantom, exY_realUsers,
    exY_BB, exY_NM, exY_JM, exY_JU, exY_NU, exY_DoFSlot, exY_DoFRate,
    n₁, n₂, hne, hn₁, hTh1, hn₂, hTh2, ?_, ?_, exY_sentUsers_n2 hne hn₂,
    fun _ hu ↦ exY_decode_real W hTh1 hlin hu,
    fun _ hu ↦ exY_decode_profile1 W hne hn₁ hTh1 hn₂ hTh2 hlin hu,
    fun _ hu ↦ exY_decode_profile2 W hne hn₁ hTh1 hn₂ hTh2 hlin hu⟩
  · rw [exY_activeUsers_n1 hn₁]
    decide
  · rw [exY_activeUsers_n2 hn₂]
    decide

end StrategyBExampleDecoding

end

end Papers.arxiv_2304_11623
