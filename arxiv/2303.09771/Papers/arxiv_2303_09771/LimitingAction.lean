module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "The spread of an epidemic: a game-theoretic approach",
   arXiv:2303.09771 (v1), https://arxiv.org/abs/2303.09771v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2303_09771.Dynamics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Limiting Action Profiles and Appendix D Analysis

The action-profile classes $A_m$ (`diseasepaper.tex:395-401`) and Appendix D lemmas determining
the limiting action profile
$a_N(S_\infty)$ on `completeGraph n` with homogeneous immunity `τ > 0`.

## Main declarations

- `Papers.arxiv_2303_09771.actionProfileClass`, `profileOfInfected`,
  `actionProfileClass_self`, `profileOfInfected_injective`,
  `mem_actionProfileClass_iff_exists_finset`, `ncard_actionProfileClass`,
  `disjoint_actionProfileClass`: action-profile classes $A_m$ and their cardinality
  `(n - 1).choose (m - 1)`.
- `Papers.arxiv_2303_09771.action_dvspMidAt_ge_of_infected_stabilized`: `\label{ac_1}`.
- `Papers.arxiv_2303_09771.dvspLimAction_eq_one_of_mem_limInfected`,
  `dvspLimAction_eq_of_notMem_limInfected`: `\label{ac_2}`.
- `Papers.arxiv_2303_09771.coe_dvspLimAction_of_lt_card_limInfected`,
  `dvspLimAction_eq_one_of_card_limInfected_le`,
  `dvspLimAction_eq_profileOfInfected_of_lt`, `dvspLimAction_mem_actionProfileClass_of_lt`:
  `\label{2}` and characterization of `dvspLimAction` in terms of `actionProfileClass`.

## Source correspondence

Source: `diseasepaper.tex` (`arXiv:2303.09771v1`):
- `diseasepaper.tex:395-401`: `actionProfileClass`, `profileOfInfected`,
  `actionProfileClass_self`, `ncard_actionProfileClass`.
- `diseasepaper.tex:1993-2068`:
  `action_dvspMidAt_ge_of_infected_stabilized`, `dvspLimAction_eq_one_of_mem_limInfected`,
  `dvspLimAction_eq_of_notMem_limInfected`, `coe_dvspLimAction_of_lt_card_limInfected`,
  `dvspLimAction_eq_one_of_card_limInfected_le`, `dvspLimAction_mem_actionProfileClass_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Finset Topology

namespace Papers.arxiv_2303_09771

section ActionProfileClass

private noncomputable def uninfectedLimitVal (n : ℕ) (τ : ℝ) (m : ℕ) : ℝ :=
  τ * (m : ℝ) / ((1 + τ) * (m : ℝ) - τ * ((n : ℝ) - 1))

private lemma uninfectedLimitVal_bounds {n m : ℕ} [NeZero n] {τ : ℝ} (hτ : 0 < τ)
    (hm : ((n : ℝ) - 1) * τ < (m : ℝ)) :
    0 < uninfectedLimitVal n τ m ∧ uninfectedLimitVal n τ m < 1 := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast NeZero.pos n)
  have hnum_pos : 0 < τ * (m : ℝ) := mul_pos hτ (lt_of_le_of_lt (mul_nonneg hn1 hτ.le) hm)
  have hden_gt : τ * (m : ℝ) < (1 + τ) * (m : ℝ) - τ * ((n : ℝ) - 1) := by linarith
  have hden_pos : 0 < (1 + τ) * (m : ℝ) - τ * ((n : ℝ) - 1) := hnum_pos.trans hden_gt
  exact ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr hden_gt⟩

/-- Limiting action-profile class $A_m \subseteq [0, 1]^n$: profiles `x` with `x 0 = 1`, `m - 1`
other coordinates equal to `1`, and remaining coordinates $\frac{\tau m}{(1+\tau)m - \tau(n-1)}$. -/
def actionProfileClass (n : ℕ) [NeZero n] (τ : ℝ) (m : ℕ) : Set (Fin n → unitInterval) :=
  {x | x 0 = 1 ∧ #((Finset.univ.erase 0).filter fun i ↦ x i = 1) = m - 1 ∧
    ∀ i : Fin n, x i ≠ 1 → (x i : ℝ) = τ * (m : ℝ) / ((1 + τ) * (m : ℝ) - τ * ((n : ℝ) - 1))}

theorem actionProfileClass_def (n : ℕ) [NeZero n] (τ : ℝ) (m : ℕ) :
    actionProfileClass n τ m =
      {x | x 0 = 1 ∧ #((Finset.univ.erase 0).filter fun i ↦ x i = 1) = m - 1 ∧
        ∀ i : Fin n, x i ≠ 1 →
          (x i : ℝ) = τ * (m : ℝ) / ((1 + τ) * (m : ℝ) - τ * ((n : ℝ) - 1))} := rfl

@[simp] theorem mem_actionProfileClass_iff {n : ℕ} [NeZero n] {τ : ℝ} {m : ℕ}
    {x : Fin n → unitInterval} : x ∈ actionProfileClass n τ m ↔
      x 0 = 1 ∧ #((Finset.univ.erase 0).filter fun i ↦ x i = 1) = m - 1 ∧
        ∀ i : Fin n, x i ≠ 1 →
          (x i : ℝ) = τ * (m : ℝ) / ((1 + τ) * (m : ℝ) - τ * ((n : ℝ) - 1)) := Iff.rfl

/-- At `m = n`, `actionProfileClass n τ n` is the singleton `{1}` of the all-ones profile. -/
theorem actionProfileClass_self (n : ℕ) [NeZero n] (τ : ℝ) : actionProfileClass n τ n = {1} := by
  ext x; simp only [mem_actionProfileClass_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx0, hcard, _⟩ ↦ funext fun i ↦ ?_, ?_⟩
  · by_cases hi0 : i = 0
    · exact hi0 ▸ hx0
    · have hc : #(Finset.univ.erase (0 : Fin n)) = n - 1 := by simp [Finset.card_erase_of_mem]
      have hfull := Finset.eq_of_subset_of_card_le
        (Finset.filter_subset (fun j ↦ x j = 1) (Finset.univ.erase 0)) (by omega)
      have hmem : i ∈ (Finset.univ.erase 0).filter (fun j ↦ x j = 1) :=
        hfull.symm ▸ Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
      exact (Finset.mem_filter.mp hmem).2
  · rintro rfl; exact ⟨rfl, by simp [Finset.card_erase_of_mem], fun _ hne ↦ absurd rfl hne⟩

/-- Canonical limiting action profile for infected set `J`: equal to `1` on `J` and
$\frac{\tau |J|}{(1 + \tau)|J| - \tau (n - 1)}$ (projected into `[0, 1]`) outside `J`. -/
noncomputable def profileOfInfected {n : ℕ} (τ : ℝ) (J : Finset (Fin n)) : Fin n → unitInterval :=
  fun i ↦ if i ∈ J then 1 else
    Set.projIcc 0 1 zero_le_one (τ * (#J : ℝ) / ((1 + τ) * (#J : ℝ) - τ * ((n : ℝ) - 1)))

theorem profileOfInfected_def {n : ℕ} (τ : ℝ) (J : Finset (Fin n)) :
    profileOfInfected τ J = fun i ↦ if i ∈ J then 1 else
      Set.projIcc 0 1 zero_le_one (τ * (#J : ℝ) / ((1 + τ) * (#J : ℝ) - τ * ((n : ℝ) - 1))) := rfl

@[simp, grind =] theorem profileOfInfected_of_mem {n : ℕ} {τ : ℝ} {J : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ J) : profileOfInfected τ J i = 1 := by simp [profileOfInfected, hi]

theorem profileOfInfected_of_notMem {n : ℕ} {τ : ℝ} {J : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ J) : profileOfInfected τ J i =
      Set.projIcc 0 1 zero_le_one (τ * (#J : ℝ) / ((1 + τ) * (#J : ℝ) - τ * ((n : ℝ) - 1))) := by
  simp [profileOfInfected, hi]

theorem coe_profileOfInfected_of_notMem_of_lt {n : ℕ} [NeZero n] {τ : ℝ}
    {J : Finset (Fin n)} {i : Fin n} (hτ : 0 < τ) (hJ : ((n : ℝ) - 1) * τ < (#J : ℝ))
    (hi : i ∉ J) :
    (profileOfInfected τ J i : ℝ) =
        τ * (#J : ℝ) / ((1 + τ) * (#J : ℝ) - τ * ((n : ℝ) - 1)) ∧
      (profileOfInfected τ J i : ℝ) < 1 := by
  obtain ⟨hpos, hlt1⟩ := uninfectedLimitVal_bounds hτ hJ
  have hcoe : (profileOfInfected τ J i : ℝ) = uninfectedLimitVal n τ #J := by
    rw [profileOfInfected_of_notMem hi]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hpos.le, hlt1.le⟩)
  exact ⟨hcoe, hcoe.trans_lt hlt1⟩

/-- In the supercritical regime `((n : ℝ) - 1) * τ < (#J : ℝ)`, `profileOfInfected τ` uniquely
determines `J`. -/
theorem profileOfInfected_injective {n : ℕ} [NeZero n] {τ : ℝ} {J₁ J₂ : Finset (Fin n)}
    (hτ : 0 < τ) (hJ₁ : ((n : ℝ) - 1) * τ < (#J₁ : ℝ)) (hJ₂ : ((n : ℝ) - 1) * τ < (#J₂ : ℝ))
    (heq : profileOfInfected τ J₁ = profileOfInfected τ J₂) : J₁ = J₂ := by
  ext i
  have h1 : i ∈ J₁ ↔ profileOfInfected τ J₁ i = 1 := ⟨profileOfInfected_of_mem,
    fun h ↦ by_contra fun hi ↦ (coe_profileOfInfected_of_notMem_of_lt hτ hJ₁ hi).2.ne (by simp [h])⟩
  have h2 : i ∈ J₂ ↔ profileOfInfected τ J₂ i = 1 := ⟨profileOfInfected_of_mem,
    fun h ↦ by_contra fun hi ↦ (coe_profileOfInfected_of_notMem_of_lt hτ hJ₂ hi).2.ne (by simp [h])⟩
  rw [h1, h2, heq]

/-- Characterization of `actionProfileClass n τ m` via `m`-element subsets `J` containing `0`. -/
theorem mem_actionProfileClass_iff_exists_finset {n : ℕ} [NeZero n] {τ : ℝ} {m : ℕ}
    {x : Fin n → unitInterval} (hτ : 0 < τ) (hm_gt : ((n : ℝ) - 1) * τ < (m : ℝ)) (hm1 : 1 ≤ m) :
    x ∈ actionProfileClass n τ m ↔
      ∃ J : Finset (Fin n), (0 : Fin n) ∈ J ∧ #J = m ∧ x = profileOfInfected τ J := by
  simp only [mem_actionProfileClass_iff]
  refine ⟨fun ⟨hx0, hcard, hval⟩ ↦ ?_, ?_⟩
  · let J := Finset.univ.filter fun i : Fin n ↦ x i = 1
    have h0J : (0 : Fin n) ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hx0⟩
    have herase : J.erase 0 = (Finset.univ.erase 0).filter (fun i ↦ x i = 1) := by
      ext i; simp [J, Finset.mem_erase]
    have hcardJ : #J = m := by
      have h1 := Finset.card_erase_add_one h0J; rw [herase, hcard] at h1; omega
    refine ⟨J, h0J, hcardJ, funext fun i ↦ ?_⟩
    by_cases hi : i ∈ J
    · rw [profileOfInfected_of_mem hi]; exact (Finset.mem_filter.mp hi).2
    · ext
      rw [(coe_profileOfInfected_of_notMem_of_lt hτ (hcardJ.symm ▸ hm_gt) hi).1, hcardJ,
        hval i fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)]
  · rintro ⟨J, h0J, rfl, rfl⟩
    have hiff : ∀ i : Fin n, profileOfInfected τ J i = 1 ↔ i ∈ J := fun i ↦
      ⟨fun h ↦ by_contra fun hi ↦
        (coe_profileOfInfected_of_notMem_of_lt hτ hm_gt hi).2.ne (by simp [h]),
       profileOfInfected_of_mem⟩
    have hfilt : (Finset.univ.erase 0).filter (fun i ↦ profileOfInfected τ J i = 1) =
        J.erase 0 := by ext i; simp [Finset.mem_erase, hiff, and_comm]
    refine ⟨profileOfInfected_of_mem h0J, by rw [hfilt, Finset.card_erase_of_mem h0J], ?_⟩
    exact fun i hne ↦ (coe_profileOfInfected_of_notMem_of_lt hτ hm_gt
      fun hi ↦ hne (profileOfInfected_of_mem hi)).1

/-- Cardinality of `actionProfileClass n τ m`: `(n - 1).choose (m - 1)`. -/
theorem ncard_actionProfileClass {n : ℕ} [NeZero n] {τ : ℝ} {m : ℕ}
    (hτ : 0 < τ) (hm_gt : ((n : ℝ) - 1) * τ < (m : ℝ)) (hm1 : 1 ≤ m) :
    (actionProfileClass n τ m).ncard = (n - 1).choose (m - 1) := by
  let F : Finset (Finset (Fin n)) := (Finset.univ.erase (0 : Fin n)).powersetCard (m - 1)
  let φ : Finset (Fin n) → (Fin n → unitInterval) := fun K ↦ profileOfInfected τ (insert 0 K)
  have hcardK : ∀ K ∈ F, (0 : Fin n) ∉ K ∧ #(insert (0 : Fin n) K) = m := by
    intro K hK; rw [Finset.mem_powersetCard] at hK
    have h0K : (0 : Fin n) ∉ K := fun h0 ↦ (Finset.mem_erase.mp (hK.1 h0)).1 rfl
    exact ⟨h0K, by rw [Finset.card_insert_of_notMem h0K, hK.2]; omega⟩
  have hset_eq : actionProfileClass n τ m = ↑(F.image φ) := by
    ext x
    rw [mem_actionProfileClass_iff_exists_finset hτ hm_gt hm1, Finset.coe_image, Set.mem_image]
    exact ⟨fun ⟨J, h0J, hcJ, hx⟩ ↦ ⟨J.erase 0, Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset_erase 0 (Finset.subset_univ _), hcJ ▸ Finset.card_erase_of_mem h0J⟩,
      by simp [φ, Finset.insert_erase h0J, hx]⟩,
      fun ⟨K, hK, hx⟩ ↦ ⟨insert 0 K, Finset.mem_insert_self 0 K, (hcardK K hK).2, hx.symm⟩⟩
  have hinj : Set.InjOn φ ↑F := fun K₁ hK₁ K₂ hK₂ heq ↦ by
    obtain ⟨h0₁, hc₁⟩ := hcardK K₁ hK₁; obtain ⟨h0₂, hc₂⟩ := hcardK K₂ hK₂
    have hins := profileOfInfected_injective hτ (hc₁.symm ▸ hm_gt) (hc₂.symm ▸ hm_gt) heq
    simpa [Finset.erase_insert h0₁, Finset.erase_insert h0₂] using
      congrArg (fun S : Finset (Fin n) ↦ S.erase 0) hins
  rw [hset_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_powersetCard]
  simp [Finset.card_erase_of_mem]

/-- Distinct profile classes $A_{m_1}$ and $A_{m_2}$ (`1 ≤ m₁`, `1 ≤ m₂`, `m₁ ≠ m₂`) are
disjoint. -/
theorem disjoint_actionProfileClass {n : ℕ} [NeZero n] (τ : ℝ) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hne : m₁ ≠ m₂) :
    Disjoint (actionProfileClass n τ m₁) (actionProfileClass n τ m₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hc₁ := (mem_actionProfileClass_iff.mp hx₁).2.1
  have hc₂ := (mem_actionProfileClass_iff.mp hx₂).2.1; omega

/-- Every `x ∈ actionProfileClass n τ m` with `m < n` and `((n : ℝ) - 1) * τ < m` differs from
`1`. -/
theorem ne_one_of_mem_actionProfileClass_of_lt {n : ℕ} [NeZero n] {τ : ℝ} {m : ℕ}
    {x : Fin n → unitInterval} (hτ : 0 < τ) (hm_gt : ((n : ℝ) - 1) * τ < (m : ℝ))
    (hm1 : 1 ≤ m) (hmn : m < n) (hx : x ∈ actionProfileClass n τ m) : x ≠ 1 := by
  obtain ⟨J, _, hJcard, rfl⟩ := (mem_actionProfileClass_iff_exists_finset hτ hm_gt hm1).mp hx
  have hsub : J ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hU ↦ by
    have hcard := congrArg Finset.card hU
    rw [hJcard, Finset.card_univ, Fintype.card_fin] at hcard; omega
  obtain ⟨i, _, hiJ⟩ := Finset.exists_of_ssubset hsub
  intro heq
  have hi1 : (profileOfInfected τ J i : ℝ) = 1 := congrArg (fun f ↦ (f i : ℝ)) heq
  exact (coe_profileOfInfected_of_notMem_of_lt hτ (hJcard.symm ▸ hm_gt) hiJ).2.ne hi1

/-- The action-profile class `actionProfileClass n τ m` is finite and hence Borel measurable. -/
theorem finite_actionProfileClass {n : ℕ} [NeZero n] (τ : ℝ) (m : ℕ) :
    (actionProfileClass n τ m).Finite := by
  let c : unitInterval := Set.projIcc 0 1 zero_le_one (uninfectedLimitVal n τ m)
  let B : Set (Fin n → unitInterval) := {x | ∀ i : Fin n, x i = 1 ∨ x i = c}
  have hB : B.Finite := by
    have hsub : ∀ _ : Fin n, ({(1 : unitInterval), c} : Set unitInterval).Finite := fun _ ↦
      (Set.finite_singleton c).insert 1
    exact Set.Finite.pi' hsub
  refine hB.subset fun x hx i ↦ ?_
  by_cases hi1 : x i = 1
  · exact Or.inl hi1
  · right
    have hval := (mem_actionProfileClass_iff.mp hx).2.2 i hi1
    ext
    dsimp only [c, uninfectedLimitVal]
    rw [← hval]
    exact (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hval ▸ (x i).2))).symm

end ActionProfileClass

section AppendixD

@[reducible] private noncomputable def cgDvsp {n : ℕ} (τ : ℝ) (S₀ : EpidemicState n)
    (v : ℕ → Fin n) := dvsp (completeGraph n) (constImmunity n τ) S₀ v

@[reducible] private noncomputable def cgLimInf {n : ℕ} (τ : ℝ) (S₀ : EpidemicState n)
    (v : ℕ → Fin n) := dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v

@[reducible] private noncomputable def cgLimAct {n : ℕ} (τ : ℝ) (S₀ : EpidemicState n)
    (v : ℕ → Fin n) := dvspLimAction (completeGraph n) (constImmunity n τ) S₀ v

private lemma sum_univ_erase_sub {n : ℕ} (f : Fin n → ℝ) (u : Fin n) :
    ∑ j ∈ Finset.univ.erase u, f j = (∑ m : Fin n, f m) - f u := by
  linarith [Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)]

private lemma infected_action_one_of_stabilized {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {t₀ : ℕ}
    (hstab : ∀ t ≥ t₀, (dvsp g τ S₀ v t).infected = (dvsp g τ S₀ v t₀).infected)
    (hone : ∀ k ∈ (dvsp g τ S₀ v t₀).infected, (dvsp g τ S₀ v t₀).action k = 1) :
    ∀ t ≥ t₀, ∀ k ∈ (dvsp g τ S₀ v t₀).infected,
      (dvsp g τ S₀ v t).action k = 1 ∧ (dvspMidAt g τ S₀ v t).action k = 1 := by
  intro t ht; induction t, ht using Nat.le_induction with
  | base =>
    intro k hk; refine ⟨hone k hk, ?_⟩
    by_cases hvk : v t₀ = k
    · rw [action_dvspMidAt, hvk, Function.update_self]
      exact bestResponse_of_mem_infected hk
    · rw [(action_dvsp_eq_of_ne hvk).1, hone k hk]
  | succ m hm ih =>
    intro k hk; refine ⟨(ih k hk).2, ?_⟩
    by_cases hvk : v (m + 1) = k
    · have hk_m1 : k ∈ (dvsp g τ S₀ v (m + 1)).infected := by rwa [hstab (m + 1) (by omega)]
      rw [action_dvspMidAt, hvk, Function.update_self]
      exact bestResponse_of_mem_infected hk_m1
    · rw [(action_dvsp_eq_of_ne hvk).1]; exact (ih k hk).2

private lemma viralExposure_completeGraph_of_infected_one {n : ℕ} {S : EpidemicState n} {u : Fin n}
    (hne : S.infected.Nonempty) (hone : ∀ k ∈ S.infected, S.action k = 1) (hu : u ∉ S.infected) :
    viralExposure (completeGraph n) S u =
      (#S.infected : ℝ) / ((∑ m : Fin n, (S.action m : ℝ)) - (S.action u : ℝ)) ∧
      (#S.infected : ℝ) ≤ (∑ m : Fin n, (S.action m : ℝ)) - (S.action u : ℝ) ∧
      0 < viralExposure (completeGraph n) S u := by
  rw [viralExposure_completeGraph]
  have hnum : ∑ j ∈ S.infected.erase u, (S.action j : ℝ) = (#S.infected : ℝ) := by
    rw [Finset.erase_eq_of_notMem hu,
      Finset.sum_congr rfl fun k hk ↦ congrArg Subtype.val (hone k hk)]; simp
  have hden := sum_univ_erase_sub (fun m : Fin n ↦ (S.action m : ℝ)) u
  have hsub : S.infected ⊆ Finset.univ.erase u := fun k hk ↦
    Finset.mem_erase.mpr ⟨fun hku ↦ hu (hku ▸ hk), Finset.mem_univ k⟩
  have hden_ge : (#S.infected : ℝ) ≤ (∑ m : Fin n, (S.action m : ℝ)) - (S.action u : ℝ) := by
    rw [← hden, ← hnum, Finset.erase_eq_of_notMem hu]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (S.action k).2.1
  have hcard_pos : (0 : ℝ) < (#S.infected : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [hnum, hden]; exact ⟨rfl, hden_ge, div_pos hcard_pos (lt_of_lt_of_le hcard_pos hden_ge)⟩

/-- Once `I(S_t)` stabilizes at nonempty `I(S_{t₀})` and all infected agents have action `1`, if
`v t_bar = i ∉ I(S_{t₀})` at `t_bar ≥ t₀`, then `a_j(Ŝ_{t_bar}) ≤ a_i(Ŝ_{t_bar})` for all
uninfected `j`. -/
theorem action_dvspMidAt_ge_of_infected_stabilized {n : ℕ} {τ : ℝ} {S₀ : EpidemicState n}
    {v : ℕ → Fin n} {t₀ t_bar : ℕ} {i j : Fin n} (hτ : 0 ≤ τ)
    (hne : (dvsp (completeGraph n) (constImmunity n τ) S₀ v t₀).infected.Nonempty)
    (hstab : ∀ t ≥ t₀, (dvsp (completeGraph n) (constImmunity n τ) S₀ v t).infected =
      (dvsp (completeGraph n) (constImmunity n τ) S₀ v t₀).infected)
    (hone : ∀ k ∈ (dvsp (completeGraph n) (constImmunity n τ) S₀ v t₀).infected,
      (dvsp (completeGraph n) (constImmunity n τ) S₀ v t₀).action k = 1)
    (ht : t₀ ≤ t_bar) (hvt : v t_bar = i)
    (hi : i ∉ (dvsp (completeGraph n) (constImmunity n τ) S₀ v t₀).infected)
    (hj : j ∉ (dvsp (completeGraph n) (constImmunity n τ) S₀ v t₀).infected) :
    (dvspMidAt (completeGraph n) (constImmunity n τ) S₀ v t_bar).action j ≤
      (dvspMidAt (completeGraph n) (constImmunity n τ) S₀ v t_bar).action i := by
  set M := dvspMidAt (completeGraph n) (constImmunity n τ) S₀ v t_bar with hM_def
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := M.action i)) with hi1 | hi_lt1
  · rw [hi1]; exact unitInterval.le_one'
  · have hM_inf : M.infected = (cgDvsp τ S₀ v t₀).infected := hstab t_bar ht
    have hM_one : ∀ k ∈ M.infected, M.action k = 1 := fun k hk ↦
      (infected_action_one_of_stabilized hstab hone t_bar ht k (hM_inf ▸ hk)).2
    obtain ⟨hri_eq, _, hri_pos⟩ :=
      viralExposure_completeGraph_of_infected_one (hM_inf ▸ hne) hM_one (hM_inf ▸ hi)
    obtain ⟨hrj_eq, hrj_ge, _⟩ :=
      viralExposure_completeGraph_of_infected_one (hM_inf ▸ hne) hM_one (hM_inf ▸ hj)
    have hri_S : viralExposure (completeGraph n) (cgDvsp τ S₀ v t_bar) i =
        viralExposure (completeGraph n) M i := by
      rw [hM_def, ← hvt, viralExposure_dvspMidAt_self]
    have hMi_br : M.action i =
        bestResponse (completeGraph n) (constImmunity n τ) (cgDvsp τ S₀ v t_bar) i := by
      rw [hM_def, action_dvspMidAt, hvt, Function.update_self]
    have hMi_coe : (M.action i : ℝ) = min 1 (τ / viralExposure (completeGraph n) M i) := by
      rw [hMi_br, coe_bestResponse_of_notMem_of_pos (hM_inf ▸ hi) (hri_S.symm ▸ hri_pos) hτ,
        hri_S, constImmunity_apply]
    have hMi_div : (M.action i : ℝ) = τ / viralExposure (completeGraph n) M i := by
      rcases le_total 1 (τ / viralExposure (completeGraph n) M i) with hge | hle
      · have hlt : (M.action i : ℝ) < 1 := Subtype.coe_lt_coe.mpr hi_lt1
        rw [hMi_coe, min_eq_left hge] at hlt; exact absurd hlt (lt_irrefl _)
      · rw [hMi_coe, min_eq_right hle]
    have hj_risk : (M.action j : ℝ) * viralExposure (completeGraph n) M j ≤ τ := by
      by_contra hgt
      have hj_next : j ∈ (cgDvsp τ S₀ v (t_bar + 1)).infected := by
        rw [infected_dvsp_succ, ← hM_def]
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa using not_le.mp hgt⟩)
      exact hj (hstab (t_bar + 1) (by omega) ▸ hj_next)
    have hcard_pos : (0 : ℝ) < (#M.infected : ℝ) := Nat.cast_pos.mpr (hM_inf ▸ hne).card_pos
    set T := ∑ m : Fin n, (M.action m : ℝ)
    have hi_lin : (M.action i : ℝ) * (#M.infected : ℝ) = τ * (T - (M.action i : ℝ)) := by
      have h := hMi_div; rw [hri_eq, div_div_eq_mul_div, eq_div_iff hcard_pos.ne'] at h; exact h
    have hj_lin : (M.action j : ℝ) * (#M.infected : ℝ) ≤ τ * (T - (M.action j : ℝ)) := by
      rw [hrj_eq, mul_div_assoc', div_le_iff₀ (lt_of_lt_of_le hcard_pos hrj_ge)] at hj_risk
      linarith
    rw [← Subtype.coe_le_coe]
    have hcomb : ((#M.infected : ℝ) + τ) * ((M.action j : ℝ) - (M.action i : ℝ)) ≤ 0 := by linarith
    exact le_of_sub_nonpos (nonpos_of_mul_nonpos_right hcomb (by linarith))

/-- Along any schedule in `infiniteSchedules n`, every `k ∈ dvspLimInfected` has limit action
`1`. -/
theorem dvspLimAction_eq_one_of_mem_limInfected {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n) {k : Fin n}
    (hk : k ∈ dvspLimInfected g τ S₀ v) : dvspLimAction g τ S₀ v k = 1 := by
  obtain ⟨t₁, ht₁⟩ := mem_dvspLimInfected_iff.mp hk
  obtain ⟨t₂, ht₂_ge, hvt₂⟩ := exists_ge_of_mem_infiniteSchedules hv k t₁
  have hk_t₂ : k ∈ (dvsp g τ S₀ v t₂).infected := infected_dvsp_mono g τ S₀ v ht₂_ge ht₁
  have hev : (fun _ : ℕ ↦ (1 : unitInterval)) =ᶠ[Filter.atTop]
      fun t ↦ (dvsp g τ S₀ v t).action k := eventually_atTop.mpr ⟨t₂ + 1, fun t ht ↦
    (action_dvsp_eq_one_of_mem_infected_move hk_t₂ hvt₂ ht).symm⟩
  exact (tendsto_const_nhds.congr' hev).limUnder_eq

private lemma exists_stabilized_and_infected_one {n : ℕ} {τ : ℝ} (S₀ : EpidemicState n)
    {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, (cgDvsp τ S₀ v t).infected = cgLimInf τ S₀ v ∧
      ∀ k ∈ cgLimInf τ S₀ v, (cgDvsp τ S₀ v t).action k = 1 ∧
        (dvspMidAt (completeGraph n) (constImmunity n τ) S₀ v t).action k = 1 := by
  classical
  obtain ⟨t_stab, hstab⟩ :=
    exists_infected_eq_dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v
  have hex_move : ∀ i : Fin n, ∃ t ≥ t_stab, v t = i :=
    fun i ↦ exists_ge_of_mem_infiniteSchedules hv i t_stab
  let M : Fin n → ℕ := fun i ↦ Nat.find (hex_move i) + 1
  let t₀ := max (t_stab + 1) ((cgLimInf τ S₀ v).sup M)
  have hstab₀ : ∀ t ≥ t₀, (cgDvsp τ S₀ v t).infected = (cgDvsp τ S₀ v t₀).infected :=
    fun t ht ↦ (hstab t (by omega)).trans (hstab t₀ (by omega)).symm
  have hone₀ : ∀ k ∈ (cgDvsp τ S₀ v t₀).infected, (cgDvsp τ S₀ v t₀).action k = 1 := by
    intro k hk; rw [hstab t₀ (by omega)] at hk
    obtain ⟨hge, hvk⟩ := Nat.find_spec (hex_move k)
    exact action_dvsp_eq_one_of_mem_infected_move (by rw [hstab _ hge]; exact hk) hvk
      (lt_of_lt_of_le (Nat.lt_succ_self _)
        (le_trans (Finset.le_sup (f := M) hk) (le_max_right _ _)))
  exact ⟨t₀, by omega, fun t ht ↦ ⟨hstab t (by omega), fun k hk ↦
    infected_action_one_of_stabilized hstab₀ hone₀ t ht k (by rwa [hstab t₀ (by omega)])⟩⟩

private lemma action_le_dvspLimAction_of_stabilized {n : ℕ} {τ : ℝ} {S₀ : EpidemicState n}
    {v : ℕ → Fin n} {t₀ : ℕ} (hτ : 0 ≤ τ) (ht₀1 : 1 ≤ t₀)
    (hstab : ∀ t ≥ t₀ - 1, (cgDvsp τ S₀ v t).infected = cgLimInf τ S₀ v) (u : Fin n) :
    (Monotone fun m ↦ (cgDvsp τ S₀ v (m + t₀)).action u) ∧
      ∀ s ≥ t₀, (cgDvsp τ S₀ v s).action u ≤ cgLimAct τ S₀ v u := by
  have hg : ∀ p q : Fin n, p ≠ q → 0 ≤ completeGraph n p q := fun p q _ ↦ completeGraph_nonneg p q
  have hτc : ∀ k : Fin n, 0 ≤ constImmunity n τ k := fun _ ↦ hτ
  have hmono : Monotone fun m ↦ (cgDvsp τ S₀ v (m + t₀)).action u :=
    monotone_nat_of_le_succ fun m ↦ by
      have hprev : (cgDvsp τ S₀ v (m + t₀ - 1)).infected = (cgDvsp τ S₀ v (m + t₀)).infected := by
        rw [hstab _ (by omega), hstab _ (by omega)]
      simpa only [Nat.add_right_comm m 1 t₀] using
        action_dvsp_mono_of_prev_infected_eq (t := m + t₀) (by omega) hprev hg hτc u
  refine ⟨hmono, fun s hs ↦ ge_of_tendsto ((tendsto_add_atTop_iff_nat t₀).mpr
    (tendsto_pi_nhds.mp (tendsto_dvsp_action S₀ v hg hτc) u))
    (eventually_atTop.mpr ⟨s - t₀, fun m hm ↦ by simpa [Nat.sub_add_cancel hs] using hmono hm⟩)⟩

private lemma dvspLimAction_eq_one_of_limInfected_empty {n : ℕ} {τ : ℝ} {S₀ : EpidemicState n}
    {v : ℕ → Fin n} (hτ : 0 ≤ τ) (hv : v ∈ infiniteSchedules n)
    (hemp : cgLimInf τ S₀ v = ∅) (i : Fin n) : cgLimAct τ S₀ v i = 1 := by
  have hI_emp : ∀ t, (cgDvsp τ S₀ v t).infected = ∅ := fun t ↦
    Finset.subset_empty.mp (hemp ▸ infected_subset_dvspLimInfected _ _ S₀ v t)
  obtain ⟨t₁, _, hvt₁⟩ := exists_gt_of_mem_infiniteSchedules hv i 0
  have hact_t₁ : (cgDvsp τ S₀ v (t₁ + 1)).action i = 1 := by
    rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hvt₁, Function.update_self]
    exact bestResponse_of_viralExposure_eq_zero (by simp [viralExposure_completeGraph, hI_emp t₁])
  have hev : (fun _ : ℕ ↦ (1 : unitInterval)) =ᶠ[Filter.atTop] fun t ↦ (cgDvsp τ S₀ v t).action i :=
    eventually_atTop.mpr ⟨t₁ + 1, fun t ht ↦ by
      have hle := (action_le_dvspLimAction_of_stabilized (t₀ := t₁ + 1) hτ (by omega)
        (fun s _ ↦ by rw [hI_emp s, hemp]) i).1 (Nat.zero_le (t - (t₁ + 1)))
      dsimp only at hle; rw [Nat.zero_add, Nat.sub_add_cancel ht, hact_t₁] at hle
      exact le_antisymm hle unitInterval.le_one'⟩
  exact (tendsto_const_nhds.congr' hev).limUnder_eq

/-- On `completeGraph n` with homogeneous immunity `0 ≤ τ`, along any schedule in
`infiniteSchedules n`, any two uninfected agents share the same limiting action. -/
theorem dvspLimAction_eq_of_notMem_limInfected {n : ℕ} {τ : ℝ} {S₀ : EpidemicState n}
    {v : ℕ → Fin n} (hτ : 0 ≤ τ) (hv : v ∈ infiniteSchedules n) {i j : Fin n}
    (hi : i ∉ dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v)
    (hj : j ∉ dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v) :
    dvspLimAction (completeGraph n) (constImmunity n τ) S₀ v i =
      dvspLimAction (completeGraph n) (constImmunity n τ) S₀ v j := by
  rcases (cgLimInf τ S₀ v).eq_empty_or_nonempty with hemp | hne
  · exact (dvspLimAction_eq_one_of_limInfected_empty hτ hv hemp i).trans
      (dvspLimAction_eq_one_of_limInfected_empty hτ hv hemp j).symm
  · suffices hsymm : ∀ {p q : Fin n}, p ∉ cgLimInf τ S₀ v → q ∉ cgLimInf τ S₀ v →
        cgLimAct τ S₀ v p ≤ cgLimAct τ S₀ v q from le_antisymm (hsymm hi hj) (hsymm hj hi)
    intro p q hp hq
    obtain ⟨t₀, _, hstab_all⟩ := exists_stabilized_and_infected_one (τ := τ) S₀ hv
    let t₁ := t₀ + 1
    have hI₁ : (cgDvsp τ S₀ v t₁).infected = cgLimInf τ S₀ v := (hstab_all t₁ (by omega)).1
    have hstab₁ : ∀ t ≥ t₁, (cgDvsp τ S₀ v t).infected = (cgDvsp τ S₀ v t₁).infected :=
      fun t ht ↦ (hstab_all t (by omega)).1.trans hI₁.symm
    have hone₁ : ∀ k ∈ (cgDvsp τ S₀ v t₁).infected, (cgDvsp τ S₀ v t₁).action k = 1 :=
      fun k hk ↦ ((hstab_all t₁ (by omega)).2 k (hI₁ ▸ hk)).1
    obtain ⟨hmono_p, _⟩ := action_le_dvspLimAction_of_stabilized (t₀ := t₁) hτ (by omega)
      (fun t ht ↦ (hstab_all t (by omega)).1) p
    obtain ⟨_, hq_le_lim⟩ := action_le_dvspLimAction_of_stabilized (t₀ := t₁) hτ (by omega)
      (fun t ht ↦ (hstab_all t (by omega)).1) q
    have hp_le_q : ∀ t ≥ t₁, (cgDvsp τ S₀ v t).action p ≤ cgLimAct τ S₀ v q := fun t ht ↦ by
      obtain ⟨s, hs, hvs⟩ := exists_ge_of_mem_infiniteSchedules hv q t
      have hdom := action_dvspMidAt_ge_of_infected_stabilized hτ (hI₁.symm ▸ hne) hstab₁ hone₁
        (le_trans ht hs) hvs (hI₁.symm ▸ hq) (hI₁.symm ▸ hp)
      have hp_mono : (cgDvsp τ S₀ v t).action p ≤ (cgDvsp τ S₀ v (s + 1)).action p := by
        simpa [Nat.sub_add_cancel ht, Nat.sub_add_cancel (le_trans ht (Nat.le_succ_of_le hs))]
          using hmono_p (show t - t₁ ≤ s + 1 - t₁ by omega)
      exact hp_mono.trans (hdom.trans (hq_le_lim (s + 1) (by omega)))
    exact le_of_tendsto (tendsto_pi_nhds.mp (tendsto_dvsp_action S₀ v
      (fun a b _ ↦ completeGraph_nonneg a b) (fun _ : Fin n ↦ hτ)) p)
      (eventually_atTop.mpr ⟨t₁, hp_le_q⟩)

private lemma uninfected_fixed_point_eq {n : ℕ} {τ : ℝ} {S₀ : EpidemicState n}
    {v : ℕ → Fin n} {i : Fin n} (hτ : 0 ≤ τ) (hv : v ∈ infiniteSchedules n)
    (hne : (cgLimInf τ S₀ v).Nonempty) (hi : i ∉ cgLimInf τ S₀ v)
    (heq_step : ∀ᶠ t in Filter.atTop, v t = i → ((cgDvsp τ S₀ v (t + 1)).action i : ℝ) =
      τ / viralExposure (completeGraph n) (cgDvsp τ S₀ v t) i) :
    (#(cgLimInf τ S₀ v) : ℝ) * (cgLimAct τ S₀ v i : ℝ) = τ * ((#(cgLimInf τ S₀ v) : ℝ) +
      (((n : ℝ) - 1 - #(cgLimInf τ S₀ v)) * (cgLimAct τ S₀ v i : ℝ))) := by
  set I_inf := cgLimInf τ S₀ v with hI_def; set a_inf := cgLimAct τ S₀ v
  obtain ⟨t₀, _, hstab_all⟩ := exists_stabilized_and_infected_one (τ := τ) S₀ hv
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp heq_step
  let F : (Fin n → unitInterval) → ℝ := fun a ↦
    (τ / (#I_inf : ℝ)) * ((#I_inf : ℝ) + ∑ j ∈ Finset.univ \ insert i I_inf, (a j : ℝ))
  have hF_cont : Continuous F := by unfold F; fun_prop
  have htend_act := tendsto_dvsp_action (τ := constImmunity n τ) S₀ v
    (fun p q _ ↦ completeGraph_nonneg p q) (fun _ ↦ hτ)
  have htend_lhs : Filter.Tendsto (fun t ↦ ((cgDvsp τ S₀ v (t + 1)).action i : ℝ))
      Filter.atTop (𝓝 (a_inf i : ℝ)) := (continuous_subtype_val.tendsto _).comp
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_pi_nhds.mp htend_act i))
  have hcard_pos : (0 : ℝ) < (#I_inf : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hfreq : ∃ᶠ t in Filter.atTop,
      ((cgDvsp τ S₀ v (t + 1)).action i : ℝ) = F (cgDvsp τ S₀ v t).action := by
    rw [frequently_atTop]; intro T
    obtain ⟨t, ht_ge, hvt⟩ := exists_ge_of_mem_infiniteSchedules hv i (max T (max t₀ t₁))
    refine ⟨t, le_trans (le_max_left _ _) ht_ge, ?_⟩
    have ht₀ : t ≥ t₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_ge
    rw [ht₁ t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht_ge) hvt]
    have hIt : (cgDvsp τ S₀ v t).infected = I_inf := (hstab_all t ht₀).1
    have hone_t : ∀ k ∈ (cgDvsp τ S₀ v t).infected, (cgDvsp τ S₀ v t).action k = 1 :=
      fun k hk ↦ ((hstab_all t ht₀).2 k (hI_def ▸ hIt ▸ hk)).1
    obtain ⟨hr_eq, _, _⟩ :=
      viralExposure_completeGraph_of_infected_one (hIt ▸ hne) hone_t (hIt ▸ hi)
    have hpart : (∑ m : Fin n, ((cgDvsp τ S₀ v t).action m : ℝ)) -
        ((cgDvsp τ S₀ v t).action i : ℝ) =
        (#I_inf : ℝ) + ∑ j ∈ Finset.univ \ insert i I_inf, ((cgDvsp τ S₀ v t).action j : ℝ) := by
      have hdisj : Disjoint I_inf (Finset.univ \ insert i I_inf) := Finset.disjoint_left.mpr
        fun k hk hmem ↦ (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_of_mem hk)
      have hunion : I_inf ∪ (Finset.univ \ insert i I_inf) = Finset.univ.erase i := by
        ext k; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          true_and, Finset.mem_erase]
        by_cases hki : k = i
        · subst hki; simp [hi]
        · simp [hki]; tauto
      rw [← sum_univ_erase_sub, ← hunion, Finset.sum_union hdisj, Finset.sum_congr rfl
        fun k hk ↦ congrArg Subtype.val (hone_t k (hIt.symm ▸ hk))]; simp
    rw [hr_eq, hIt, hpart, div_div_eq_mul_div]; dsimp only [F]; rw [div_mul_eq_mul_div]
  have heq_lim : (a_inf i : ℝ) = F a_inf :=
    tendsto_nhds_unique_of_frequently_eq htend_lhs ((hF_cont.tendsto _).comp htend_act) hfreq
  have hsum_lim : ∑ j ∈ Finset.univ \ insert i I_inf, (a_inf j : ℝ) =
      ((n : ℝ) - 1 - (#I_inf : ℝ)) * (a_inf i : ℝ) := by
    have hconst : ∀ j ∈ Finset.univ \ insert i I_inf, (a_inf j : ℝ) = (a_inf i : ℝ) := fun j hj ↦
      congrArg Subtype.val (dvspLimAction_eq_of_notMem_limInfected hτ hv
        (fun h ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert_of_mem h)) hi)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hc_sdiff : #(Finset.univ \ insert i I_inf) = n - (#I_inf + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
        Finset.card_insert_of_notMem hi]
    have hle_n : #I_inf + 1 ≤ n := by
      have h := Finset.card_le_univ (insert i I_inf)
      rwa [Finset.card_insert_of_notMem hi, Fintype.card_fin] at h
    rw [hc_sdiff, Nat.cast_sub hle_n, Nat.cast_add, Nat.cast_one]; ring
  dsimp only [F] at heq_lim
  rw [hsum_lim, div_mul_eq_mul_div, eq_div_iff hcard_pos.ne'] at heq_lim; linarith

/-- Supercritical limiting action formula: when `((n : ℝ) - 1) * τ < #I_∞`, every `i ∉ I_∞` has
limiting action $\frac{\tau |I_\infty|}{(1 + \tau)|I_\infty| - \tau (n - 1)} < 1$. -/
theorem coe_dvspLimAction_of_lt_card_limInfected {n : ℕ} {τ : ℝ} {S₀ : EpidemicState n}
    {v : ℕ → Fin n} {i : Fin n} (hτ : 0 < τ) (hv : v ∈ infiniteSchedules n)
    (hlt : ((n : ℝ) - 1) * τ <
      (#(dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v) : ℝ))
    (hi : i ∉ dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v) :
    (dvspLimAction (completeGraph n) (constImmunity n τ) S₀ v i : ℝ) =
        τ * (#(dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v) : ℝ) /
          ((1 + τ) * (#(dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v) : ℝ) -
            τ * ((n : ℝ) - 1)) ∧
      (dvspLimAction (completeGraph n) (constImmunity n τ) S₀ v i : ℝ) < 1 := by
  have _ : NeZero n := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  set I_inf := cgLimInf τ S₀ v with hI_def
  have hI_pos : (0 : ℝ) < (#I_inf : ℝ) :=
    lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Fin.pos i)) hτ.le) hlt
  have hne : I_inf.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hI_pos)
  obtain ⟨t₀, _, hstab_all⟩ := exists_stabilized_and_infected_one (τ := τ) S₀ hv
  have heq_step : ∀ᶠ t in Filter.atTop, v t = i → ((cgDvsp τ S₀ v (t + 1)).action i : ℝ) =
      τ / viralExposure (completeGraph n) (cgDvsp τ S₀ v t) i :=
    eventually_atTop.mpr ⟨t₀, fun t ht hvt ↦ by
      have hIt : (cgDvsp τ S₀ v t).infected = I_inf := (hstab_all t ht).1
      have hone_t : ∀ k ∈ (cgDvsp τ S₀ v t).infected, (cgDvsp τ S₀ v t).action k = 1 :=
        fun k hk ↦ ((hstab_all t ht).2 k (hI_def ▸ hIt ▸ hk)).1
      have hi_t : i ∉ (cgDvsp τ S₀ v t).infected := fun h ↦ hi (by rwa [hIt, hI_def] at h)
      obtain ⟨hr_eq, _, hr_pos⟩ :=
        viralExposure_completeGraph_of_infected_one (hIt ▸ hne) hone_t hi_t
      have hden_le : (∑ m : Fin n, ((cgDvsp τ S₀ v t).action m : ℝ)) -
          ((cgDvsp τ S₀ v t).action i : ℝ) ≤ (n : ℝ) - 1 := by
        rw [← sum_univ_erase_sub]
        exact (Finset.sum_le_sum fun j _ ↦ ((cgDvsp τ S₀ v t).action j).2.2).trans_eq
          (by simp [Finset.card_erase_of_mem, Nat.cast_sub (Fin.pos i)])
      have hdiv_lt : τ / viralExposure (completeGraph n) (cgDvsp τ S₀ v t) i < 1 := by
        rw [hr_eq, hIt, div_div_eq_mul_div, div_lt_one hI_pos]; nlinarith
      rw [show (cgDvsp τ S₀ v (t + 1)).action i =
        bestResponse (completeGraph n) (constImmunity n τ) (cgDvsp τ S₀ v t) i by
          rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hvt, Function.update_self],
        coe_bestResponse_of_notMem_of_pos hi_t hr_pos hτ.le, constImmunity_apply,
        min_eq_right hdiv_lt.le]⟩
  have hfp := uninfected_fixed_point_eq hτ.le hv hne hi heq_step
  have hnum_pos : 0 < τ * (#I_inf : ℝ) := mul_pos hτ hI_pos
  have hden_pos : 0 < (1 + τ) * (#I_inf : ℝ) - τ * ((n : ℝ) - 1) := by linarith
  have hval : (cgLimAct τ S₀ v i : ℝ) = uninfectedLimitVal n τ #I_inf :=
    eq_div_of_mul_eq hden_pos.ne' (by linarith)
  exact ⟨hval, hval.trans_lt (uninfectedLimitVal_bounds hτ hlt).2⟩

/-- Subcritical limiting action formula: when `(#I_∞ : ℝ) ≤ ((n : ℝ) - 1) * τ`, `dvspLimAction` is
identically `1`. -/
theorem dvspLimAction_eq_one_of_card_limInfected_le {n : ℕ} {τ : ℝ} {S₀ : EpidemicState n}
    {v : ℕ → Fin n} (hτ : 0 < τ) (hv : v ∈ infiniteSchedules n)
    (hle : (#(dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v) : ℝ) ≤
      ((n : ℝ) - 1) * τ) :
    dvspLimAction (completeGraph n) (constImmunity n τ) S₀ v = 1 := by
  set I_inf := cgLimInf τ S₀ v with hI_def
  funext i; by_cases hi : i ∈ I_inf
  · exact dvspLimAction_eq_one_of_mem_limInfected hv hi
  · rcases I_inf.eq_empty_or_nonempty with hemp | hne
    · exact dvspLimAction_eq_one_of_limInfected_empty hτ.le hv hemp i
    · by_contra hne1
      have hlt1 : (cgLimAct τ S₀ v i : ℝ) < 1 :=
        lt_of_le_of_ne (cgLimAct τ S₀ v i).2.2 (unitInterval.coe_ne_one.mpr hne1)
      obtain ⟨t₀, _, hstab_all⟩ := exists_stabilized_and_infected_one (τ := τ) S₀ hv
      let t₁ := t₀ + 1
      obtain ⟨_, hle_lim⟩ := action_le_dvspLimAction_of_stabilized (t₀ := t₁) hτ.le (by omega)
        (fun t ht ↦ (hstab_all t (by omega)).1) i
      have heq_step : ∀ᶠ t in Filter.atTop, v t = i → ((cgDvsp τ S₀ v (t + 1)).action i : ℝ) =
          τ / viralExposure (completeGraph n) (cgDvsp τ S₀ v t) i :=
        eventually_atTop.mpr ⟨t₁, fun t ht hvt ↦ by
          have hIt : (cgDvsp τ S₀ v t).infected = I_inf := (hstab_all t (by omega)).1
          have hone_t : ∀ k ∈ (cgDvsp τ S₀ v t).infected, (cgDvsp τ S₀ v t).action k = 1 :=
            fun k hk ↦ ((hstab_all t (by omega)).2 k (hI_def ▸ hIt ▸ hk)).1
          have hi_t : i ∉ (cgDvsp τ S₀ v t).infected := fun h ↦ hi (by rwa [hIt, hI_def] at h)
          obtain ⟨_, _, hr_pos⟩ :=
            viralExposure_completeGraph_of_infected_one (hIt ▸ hne) hone_t hi_t
          have hlt_step : ((cgDvsp τ S₀ v (t + 1)).action i : ℝ) < 1 :=
            lt_of_le_of_lt (Subtype.coe_le_coe.mpr (hle_lim (t + 1) (by omega))) hlt1
          have hcoe : ((cgDvsp τ S₀ v (t + 1)).action i : ℝ) =
              min 1 (τ / viralExposure (completeGraph n) (cgDvsp τ S₀ v t) i) := by
            rw [show (cgDvsp τ S₀ v (t + 1)).action i =
              bestResponse (completeGraph n) (constImmunity n τ) (cgDvsp τ S₀ v t) i by
                rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hvt, Function.update_self],
              coe_bestResponse_of_notMem_of_pos hi_t hr_pos hτ.le, constImmunity_apply]
          rcases le_total 1 (τ / viralExposure (completeGraph n) (cgDvsp τ S₀ v t) i) with
            hge | hle'
          · rw [hcoe, min_eq_left hge] at hlt_step; exact absurd hlt_step (lt_irrefl _)
          · rw [hcoe, min_eq_right hle']⟩
      have hfp := uninfected_fixed_point_eq hτ.le hv hne hi heq_step
      set γ := (cgLimAct τ S₀ v i : ℝ)
      have hlhs_pos : 0 < τ * (#I_inf : ℝ) * (1 - γ) :=
        mul_pos (mul_pos hτ (Nat.cast_pos.mpr hne.card_pos)) (sub_pos.mpr hlt1)
      have hrhs_nonpos : ((#I_inf : ℝ) - ((n : ℝ) - 1) * τ) * γ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (cgLimAct τ S₀ v i).2.1
      linarith

/-- Supercritical action-profile identity: when `((n : ℝ) - 1) * τ < #I_∞`,
`dvspLimAction = profileOfInfected τ I_∞`. -/
theorem dvspLimAction_eq_profileOfInfected_of_lt {n : ℕ} [NeZero n] {τ : ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} (hτ : 0 < τ) (hv : v ∈ infiniteSchedules n)
    (hlt : ((n : ℝ) - 1) * τ <
      (#(dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v) : ℝ)) :
    dvspLimAction (completeGraph n) (constImmunity n τ) S₀ v =
      profileOfInfected τ (dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v) := by
  funext i; by_cases hi : i ∈ cgLimInf τ S₀ v
  · rw [profileOfInfected_of_mem hi]; exact dvspLimAction_eq_one_of_mem_limInfected hv hi
  · ext
    rw [(coe_dvspLimAction_of_lt_card_limInfected hτ hv hlt hi).1,
      (coe_profileOfInfected_of_notMem_of_lt hτ hlt hi).1]

/-- Supercritical action-profile class membership: when `0 ∈ I_∞` and `((n : ℝ) - 1) * τ < #I_∞`,
`dvspLimAction` belongs to `actionProfileClass n τ #I_∞`. -/
theorem dvspLimAction_mem_actionProfileClass_of_lt {n : ℕ} [NeZero n] {τ : ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} (hτ : 0 < τ) (hv : v ∈ infiniteSchedules n)
    (h0 : (0 : Fin n) ∈ dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v)
    (hlt : ((n : ℝ) - 1) * τ <
      (#(dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v) : ℝ)) :
    dvspLimAction (completeGraph n) (constImmunity n τ) S₀ v ∈
      actionProfileClass n τ #(dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v) := by
  rw [mem_actionProfileClass_iff_exists_finset hτ hlt (Finset.card_pos.mpr ⟨0, h0⟩)]
  exact ⟨cgLimInf τ S₀ v, h0, rfl, dvspLimAction_eq_profileOfInfected_of_lt hτ hv hlt⟩

end AppendixD

end Papers.arxiv_2303_09771
