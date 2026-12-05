module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.KServer231Upper
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for Offline $k$-Server on Subclasses of $\mathrm{Av}(231)$ and $t$-Separable Inputs

Formalization of Sections 6.1.2 and 6.1.3 of Berendsohn, Kozma, and Opler (`arXiv:2310.04236v1`),
under standard Lean axioms.

## Main declarations

- `splitEndpointConfig`, `exists_kServerScheduleOn_of_avoids_231_and_pattern`, and
  `kServerOpt_le_of_avoids231_and_pattern` (**Theorem `p:k-server-sep-subclasses-ind`**):
  `OPT_{2^{m+1}}(X) ≤ 2^{m+2}` for `(231, π)`-avoiding inputs where `π ∈ Av_m(231)`.
- `sepEndpointConfig`, `gSepBound`, `fSepBound`, `exists_kServerScheduleOn_isKSeparable`,
  `exists_kServerScheduleOn_isKSeparable_of_thresh`, and `kServerOpt_le_of_isKSeparable`
  (**Theorem `p:k-server-sep-ub`**):
  `OPT_k(X) ≤ 4 k (t + 1) (n^{1 / (⌊log_2 k⌋ + 1)} + 1)` for `t`-separable inputs.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Subclasses of $\mathrm{Av}(231)$ (Section 6.1.2) -/

/-- Endpoint server configuration on `[a, c]` in Section 6.1.2: `2 ^ m` servers at `a` and
`2 ^ m` servers at `c`. -/
def splitEndpointConfig (m : ℕ) (a c : ℝ) : Fin (2 ^ (m + 1)) → ℝ :=
  fun j ↦ if j.val < 2 ^ m then a else c

theorem splitEndpointConfig_def (m : ℕ) (a c : ℝ) :
    splitEndpointConfig m a c = fun j ↦ if j.val < 2 ^ m then a else c := rfl

private theorem splitEndpointConfig_mem_Icc (m : ℕ) {a c : ℝ} (hac : a ≤ c)
    (j : Fin (2 ^ (m + 1))) : splitEndpointConfig m a c j ∈ Set.Icc a c := by
  dsimp only [splitEndpointConfig]; split_ifs; exacts [⟨le_rfl, hac⟩, ⟨hac, le_rfl⟩]

private theorem sum_const_filter_lt_pow (m : ℕ) (v : ℝ) :
    (∑ j : Fin (2 ^ (m + 1)), if j.val < 2 ^ m then v else 0) = ((2 ^ m : ℕ) : ℝ) * v := by
  have hfilter : (Finset.univ.filter fun j : Fin (2 ^ (m + 1)) ↦ j.val < 2 ^ m).card = 2 ^ m := by
    refine (Finset.card_bij (fun (r : Fin (2 ^ m)) _ ↦
        (⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))⟩ :
          Fin (2 ^ (m + 1))))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _,
        Fin.ext rfl⟩)).symm.trans (Finset.card_fin _)
  rw [← Finset.sum_filter, Finset.sum_const, hfilter, nsmul_eq_mul]

private theorem sum_const_filter_ge_pow (m : ℕ) (v : ℝ) :
    (∑ j : Fin (2 ^ (m + 1)), if 2 ^ m ≤ j.val then v else 0) = ((2 ^ m : ℕ) : ℝ) * v := by
  have hfilter : (Finset.univ.filter fun j : Fin (2 ^ (m + 1)) ↦ 2 ^ m ≤ j.val).card = 2 ^ m := by
    refine (Finset.card_bij (fun (r : Fin (2 ^ m)) _ ↦
        (⟨2 ^ m + r.val, by rw [pow_succ]; omega⟩ : Fin (2 ^ (m + 1))))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ by
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have hge := (Finset.mem_filter.mp hj).2; have hjlt := j.isLt
        exact ⟨⟨j.val - 2 ^ m, by omega⟩, Finset.mem_univ _,
          Fin.ext (by simp; omega)⟩)).symm.trans (Finset.card_fin _)
  rw [← Finset.sum_filter, Finset.sum_const, hfilter, nsmul_eq_mul]

private theorem sum_ite_lt_two_pow (m : ℕ) (v w : ℝ) :
    (∑ j : Fin (2 ^ (m + 1)), if j.val < 2 ^ m then v else w) =
      ((2 ^ m : ℕ) : ℝ) * v + ((2 ^ m : ℕ) : ℝ) * w := by
  have hsplit : ∀ j : Fin (2 ^ (m + 1)),
      (if j.val < 2 ^ m then v else w) =
        (if j.val < 2 ^ m then v else 0) + (if 2 ^ m ≤ j.val then w else 0) := fun j ↦ by
    by_cases h : j.val < 2 ^ m
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.not_lt.mp h]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_const_filter_lt_pow, sum_const_filter_ge_pow]

private theorem two_pow_sum_three (m : ℕ) :
    ((2 ^ m : ℕ) : ℝ) + ((2 ^ (m + 1) : ℕ) : ℝ) + ((2 ^ m : ℕ) : ℝ) =
      ((2 ^ (m + 2) : ℕ) : ℝ) := by
  have hnat : 2 ^ m + 2 ^ (m + 1) + 2 ^ m = 2 ^ (m + 2) := by ring
  exact_mod_cast hnat

private theorem exists_perm231_decomp {r : ℕ} (π : Equiv.Perm (Fin (r + 1)))
    (hπ : PermAvoidsPattern π pattern231) :
    ∃ (m₁ m₂ : ℕ) (hm : 1 + m₁ + m₂ = r + 1)
      (α : Equiv.Perm (Fin m₁)) (β : Equiv.Perm (Fin m₂)),
      PermAvoidsPattern α pattern231 ∧ PermAvoidsPattern β pattern231 ∧
      (π 0).val = m₁ ∧
      (∀ u : Fin m₁, (π ⟨1 + u.val, by omega⟩).val = (α u).val) ∧
      (∀ v : Fin m₂, (π ⟨1 + m₁ + v.val, by omega⟩).val = m₁ + 1 + (β v).val) := by
  rcases exists_decomp_of_avoids_231 (X := fun i : Fin (r + 1) ↦ (π i : ℝ)) hπ with
    ⟨m₁, m₂, hm, hleft, hright, hα_av, hβ_av⟩
  have hlt_left : ∀ u : Fin m₁, (π ⟨1 + u.val, by omega⟩).val < (π 0).val := fun u ↦
    lt_of_le_of_ne (by exact_mod_cast hleft u) fun h ↦ by
      have := congrArg Fin.val (π.injective (Fin.ext h)); dsimp at this; omega
  have hgt_right : ∀ v : Fin m₂, (π 0).val < (π ⟨1 + m₁ + v.val, by omega⟩).val := fun v ↦
    lt_of_le_of_ne (by exact_mod_cast hright v) fun h ↦ by
      have := congrArg Fin.val (π.injective (Fin.ext h)); dsimp at this; omega
  have hm₁_le : m₁ ≤ (π 0).val := by
    let f : Fin m₁ ↪ Fin (π 0).val :=
      ⟨fun u ↦ ⟨(π ⟨1 + u.val, by omega⟩).val, hlt_left u⟩, fun u₁ u₂ h ↦ by
        have := congrArg Fin.val (π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
        dsimp at this; exact Fin.ext (by omega)⟩
    simpa using Fintype.card_le_of_injective f f.injective
  have hm₂_le : m₂ ≤ r - (π 0).val := by
    let f : Fin m₂ ↪ Fin (r - (π 0).val) :=
      ⟨fun v ↦ ⟨(π ⟨1 + m₁ + v.val, by omega⟩).val - ((π 0).val + 1), by
          have := hgt_right v; have := (π ⟨1 + m₁ + v.val, by omega⟩).isLt; omega⟩,
        fun v₁ v₂ h ↦ by
          have hv : (π ⟨1 + m₁ + v₁.val, by omega⟩).val - ((π 0).val + 1) =
              (π ⟨1 + m₁ + v₂.val, by omega⟩).val - ((π 0).val + 1) := by
            simpa using congrArg Fin.val h
          have := hgt_right v₁; have := hgt_right v₂
          have := congrArg Fin.val (π.injective (Fin.ext (by omega :
            (π ⟨1 + m₁ + v₁.val, by omega⟩).val = (π ⟨1 + m₁ + v₂.val, by omega⟩).val)))
          dsimp at this; exact Fin.ext (by omega)⟩
    simpa using Fintype.card_le_of_injective f f.injective
  have hp0_eq : (π 0).val = m₁ := by omega
  let α : Equiv.Perm (Fin m₁) := Equiv.ofBijective
    (fun u : Fin m₁ ↦ ⟨(π ⟨1 + u.val, by omega⟩).val, hp0_eq ▸ hlt_left u⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u₁ u₂ h ↦ by
      have := congrArg Fin.val (π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
      dsimp at this; exact Fin.ext (by omega), rfl⟩)
  let β : Equiv.Perm (Fin m₂) := Equiv.ofBijective
    (fun v : Fin m₂ ↦ ⟨(π ⟨1 + m₁ + v.val, by omega⟩).val - (m₁ + 1), by
      have hlt_r := (π ⟨1 + m₁ + v.val, by omega⟩).isLt
      have hgt := hp0_eq ▸ hgt_right v
      omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun v₁ v₂ h ↦ by
      have hv : (π ⟨1 + m₁ + v₁.val, by omega⟩).val - (m₁ + 1) =
          (π ⟨1 + m₁ + v₂.val, by omega⟩).val - (m₁ + 1) := by
        simpa using congrArg Fin.val h
      have := hp0_eq; have := hgt_right v₁; have := hgt_right v₂
      have := congrArg Fin.val (π.injective (Fin.ext (by omega :
        (π ⟨1 + m₁ + v₁.val, by omega⟩).val = (π ⟨1 + m₁ + v₂.val, by omega⟩).val)))
      dsimp at this; exact Fin.ext (by omega), rfl⟩)
  refine ⟨m₁, m₂, hm, α, β, ?_, ?_, hp0_eq, fun _ ↦ rfl, fun v ↦ ?_⟩
  · rintro ⟨ι, hι⟩; apply hα_av; refine ⟨ι, fun a b ↦ ?_⟩
    have h1 := hι a b; simp only [α, Equiv.ofBijective_apply, Nat.cast_lt] at h1 ⊢; exact h1
  · rintro ⟨ι, hι⟩; apply hβ_av; refine ⟨ι, fun a b ↦ ?_⟩
    have h1 := hι a b; simp only [β, Equiv.ofBijective_apply, Nat.cast_lt] at h1 ⊢
    have := hgt_right (ι a); have := hgt_right (ι b); omega
  · simp only [β, Equiv.ofBijective_apply]; have := hgt_right v; omega

private theorem avoids_left_or_right_of_avoids_perm231 {r n₁ n₂ : ℕ}
    {π : Equiv.Perm (Fin (r + 1))} {m₁ m₂ : ℕ} (hm : 1 + m₁ + m₂ = r + 1)
    {α : Equiv.Perm (Fin m₁)} {β : Equiv.Perm (Fin m₂)} (hp0 : (π 0).val = m₁)
    (hα_eq : ∀ u : Fin m₁, (π ⟨1 + u.val, by omega⟩).val = (α u).val)
    (hβ_eq : ∀ v : Fin m₂, (π ⟨1 + m₁ + v.val, by omega⟩).val = m₁ + 1 + (β v).val)
    {X : Fin (1 + n₁ + n₂) → ℝ} (hX_gp : InGeneralPositionSeq X)
    (hX₁_le : ∀ u : Fin n₁, X ⟨1 + u.val, by omega⟩ ≤ X 0)
    (hX₂_ge : ∀ v : Fin n₂, X 0 ≤ X ⟨1 + n₁ + v.val, by omega⟩)
    (hX_av : SeqAvoidsPattern X π) :
    SeqAvoidsPattern (fun u : Fin n₁ ↦ X ⟨1 + u.val, by omega⟩) α ∨
      SeqAvoidsPattern (fun v : Fin n₂ ↦ X ⟨1 + n₁ + v.val, by omega⟩) β := by
  by_contra hboth; rw [not_or] at hboth; rcases hboth with ⟨h1, h2⟩
  have h1c : SeqContainsPattern (fun u : Fin n₁ ↦ X ⟨1 + u.val, by omega⟩) α :=
    Classical.not_not.mp h1
  have h2c : SeqContainsPattern (fun v : Fin n₂ ↦ X ⟨1 + n₁ + v.val, by omega⟩) β :=
    Classical.not_not.mp h2
  rcases h1c with ⟨ι₁, hι₁⟩; rcases h2c with ⟨ι₂, hι₂⟩; apply hX_av
  let f : Fin (r + 1) → Fin (1 + n₁ + n₂) := fun i ↦
    if hi0 : i.val = 0 then 0
    else if hi1 : i.val < 1 + m₁ then ⟨1 + (ι₁ ⟨i.val - 1, by omega⟩).val, by omega⟩
    else ⟨1 + n₁ + (ι₂ ⟨i.val - (1 + m₁), by
      have hm_eq : 1 + m₁ + m₂ = r + 1 := hm; have := i.isLt; omega⟩).val, by omega⟩
  have hf_mono : StrictMono f := by
    intro a b hab; have habv : a.val < b.val := hab; dsimp only [f]
    by_cases ha0 : a.val = 0
    · have hb0 : b.val ≠ 0 := by omega
      by_cases hb1 : b.val < 1 + m₁
      · simp only [ha0, hb0, hb1, ↓reduceDIte, Fin.lt_def, Fin.val_zero]; omega
      · simp only [ha0, hb0, hb1, ↓reduceDIte, Fin.lt_def, Fin.val_zero]; omega
    · have hb0 : b.val ≠ 0 := by omega
      by_cases ha1 : a.val < 1 + m₁
      · by_cases hb1 : b.val < 1 + m₁
        · simp only [ha0, ha1, hb0, hb1, ↓reduceDIte, Fin.lt_def]
          exact Nat.add_lt_add_left
            (Fin.lt_def.mp (ι₁.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega)))) 1
        · simp only [ha0, ha1, hb0, hb1, ↓reduceDIte, Fin.lt_def]
          have := (ι₁ ⟨a.val - 1, by omega⟩).isLt; omega
      · have hb1 : ¬ b.val < 1 + m₁ := by omega
        simp only [ha0, ha1, hb0, hb1, ↓reduceDIte, Fin.lt_def]
        exact Nat.add_lt_add_left
          (Fin.lt_def.mp (ι₂.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega)))) (1 + n₁)
  have hlt1 : ∀ u : Fin m₁, X ⟨1 + (ι₁ u).val, by omega⟩ < X 0 := fun u ↦
    lt_of_le_of_ne (hX₁_le (ι₁ u)) fun h ↦ by
      have := congrArg Fin.val (hX_gp h); dsimp at this; omega
  have hgt2 : ∀ v : Fin m₂, X 0 < X ⟨1 + n₁ + (ι₂ v).val, by omega⟩ := fun v ↦
    lt_of_le_of_ne (hX₂_ge (ι₂ v)) fun h ↦ by
      have := congrArg Fin.val (hX_gp h); dsimp at this; omega
  have hpi_val : ∀ k : Fin (r + 1),
      (π k).val = if hk0 : k.val = 0 then m₁
        else if hk1 : k.val < 1 + m₁ then (α ⟨k.val - 1, by omega⟩).val
        else m₁ + 1 + (β ⟨k.val - (1 + m₁), by
          have hm_eq : 1 + m₁ + m₂ = r + 1 := hm; have := k.isLt; omega⟩).val := by
    intro k; split_ifs with hk0 hk1
    · have : k = 0 := Fin.ext hk0; subst this; exact hp0
    · have hk_eq : k = ⟨1 + (⟨k.val - 1, by omega⟩ : Fin m₁).val, by omega⟩ := by ext; simp; omega
      have hπ_eq := congrArg π hk_eq
      rw [hπ_eq, hα_eq]
    · have hk_eq : k = ⟨1 + m₁ + (⟨k.val - (1 + m₁), by
          have hm_eq : 1 + m₁ + m₂ = r + 1 := hm; have := k.isLt; omega⟩ : Fin m₂).val,
          by omega⟩ := by ext; simp; omega
      have hπ_eq := congrArg π hk_eq
      rw [hπ_eq, hβ_eq]
  refine ⟨OrderEmbedding.ofStrictMono f hf_mono, fun a b ↦ ?_⟩
  simp only [OrderEmbedding.coe_ofStrictMono, Fin.lt_def, hpi_val]; dsimp only [f]
  by_cases ha0 : a.val = 0
  · by_cases hb0 : b.val = 0
    · simp only [ha0, hb0, ↓reduceDIte, lt_self_iff_false]
    · by_cases hb1 : b.val < 1 + m₁
      · simp only [ha0, hb0, hb1, ↓reduceDIte]
        exact ⟨fun h ↦ absurd h (not_lt.mpr (le_of_lt (hlt1 _))),
          fun h ↦ absurd h (not_lt.mpr (Nat.le_of_lt (α _).isLt))⟩
      · simp only [ha0, hb0, hb1, ↓reduceDIte]
        exact ⟨fun _ ↦ by omega, fun _ ↦ hgt2 _⟩
  · by_cases ha1 : a.val < 1 + m₁
    · by_cases hb0 : b.val = 0
      · simp only [ha0, ha1, hb0, ↓reduceDIte]
        exact ⟨fun _ ↦ (α _).isLt, fun _ ↦ hlt1 _⟩
      · by_cases hb1 : b.val < 1 + m₁
        · simp only [ha0, ha1, hb0, hb1, ↓reduceDIte]
          exact (hι₁ _ _).trans Fin.lt_def
        · simp only [ha0, ha1, hb0, hb1, ↓reduceDIte]
          have := (α ⟨a.val - 1, by omega⟩).isLt
          exact ⟨fun _ ↦ by omega, fun _ ↦ lt_trans (hlt1 _) (hgt2 _)⟩
    · by_cases hb0 : b.val = 0
      · simp only [ha0, ha1, hb0, ↓reduceDIte]
        exact ⟨fun h ↦ absurd h (not_lt.mpr (le_of_lt (hgt2 _))),
          fun h ↦ absurd h (not_lt.mpr (by omega))⟩
      · by_cases hb1 : b.val < 1 + m₁
        · simp only [ha0, ha1, hb0, hb1, ↓reduceDIte]
          have := (α ⟨b.val - 1, by omega⟩).isLt
          exact ⟨fun h ↦ absurd h (not_lt.mpr (le_of_lt (lt_trans (hlt1 _) (hgt2 _)))),
            fun h ↦ absurd h (not_lt.mpr (by omega))⟩
        · simp only [ha0, ha1, hb0, hb1, ↓reduceDIte]
          refine (hι₂ _ _).trans (Fin.lt_def.trans ?_)
          omega

private theorem serve_splitEndpoint_left {m₁' m' n₁ : ℕ} (hm₁_lt : m₁' < m')
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {X₁ : Fin n₁ → ℝ}
    {q₁ : Fin (n₁ + 1) → Fin (2 ^ (m₁' + 1)) → ℝ}
    (hq₁ : ValidKServerScheduleOn (2 ^ (m₁' + 1)) n₁ a b
      (splitEndpointConfig m₁' a b) X₁ q₁)
    (hq₁_cost : kServerScheduleCostTo (2 ^ (m₁' + 1)) n₁ q₁
      (splitEndpointConfig m₁' a b) ≤ (b - a) * ((2 ^ (m₁' + 2) : ℕ) : ℝ)) :
    ∃ q₀₁ : Fin (n₁ + 1 + 1) → Fin (2 ^ (m' + 1)) → ℝ,
      ValidKServerScheduleOn (2 ^ (m' + 1)) (n₁ + 1) a c
        (splitEndpointConfig m' a c) (Fin.cons b X₁) q₀₁ ∧
      kServerScheduleCostTo (2 ^ (m' + 1)) (n₁ + 1) q₀₁ (splitEndpointConfig m' b c) ≤
        ((2 ^ m' : ℕ) : ℝ) * (b - a) + (b - a) * ((2 ^ (m₁' + 2) : ℕ) : ℝ) := by
  have hac : a ≤ c := le_trans hab hbc
  have hpow_le : 2 ^ (m₁' + 1) ≤ 2 ^ m' := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow1_lt2 : 2 ^ m₁' < 2 ^ (m₁' + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  let init₁ : Fin (2 ^ (m' + 1)) → ℝ := fun j ↦
    if j.val < 2 ^ m₁' then a else if j.val < 2 ^ (m₁' + 1) then b
    else if j.val < 2 ^ m' then a else c
  let emb₁ : Fin (2 ^ (m₁' + 1)) ↪ Fin (2 ^ (m' + 1)) :=
    ⟨fun s ↦ ⟨s.val, lt_of_lt_of_le s.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hfin_emb₁ : (fun s : Fin (2 ^ (m₁' + 1)) ↦ init₁ (emb₁ s)) =
      splitEndpointConfig m₁' a b := by
    ext s; dsimp only [init₁, splitEndpointConfig]
    have hemb_val : (emb₁ s).val = s.val := rfl
    rw [hemb_val]
    by_cases hslt : s.val < 2 ^ m₁'; exacts [by simp [hslt], by simp [hslt]]
  rcases validKServerScheduleOn_embed_servers emb₁ (init := init₁)
      (fun j ↦ by dsimp only [init₁]; split_ifs <;> exact ⟨by linarith, by linarith⟩)
      (fun _ _ ↦ rfl) ⟨by rw [hfin_emb₁]; exact hq₁.1,
        fun i s ↦ ⟨(hq₁.2.1 i s).1, le_trans (hq₁.2.1 i s).2 hbc⟩, hq₁.2.2⟩ with
    ⟨q₁', hq₁', hq₁'_cost⟩
  rw [hfin_emb₁] at hq₁'_cost
  let q₀₁ : Fin (n₁ + 1 + 1) → Fin (2 ^ (m' + 1)) → ℝ :=
    Fin.cons (splitEndpointConfig m' a c) q₁'
  obtain ⟨hq₀₁, hq₀₁_cost⟩ := validKServerScheduleOn_prepend
      (init := splitEndpointConfig m' a c)
      (init₁ := init₁) (fin := init₁) (x₀ := b)
      (splitEndpointConfig_mem_Icc m' hac)
      ⟨⟨2 ^ m₁', lt_of_lt_of_le hpow1_lt2
        (le_trans hpow_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)))⟩,
        by simp [init₁, hpow1_lt2]⟩ hq₁'
  have hq₀₁_mid := validKServerScheduleOn_change_fin q₀₁ init₁ (splitEndpointConfig m' b c)
  have hshift_sum :
      (∑ j : Fin (2 ^ (m' + 1)), |init₁ j - splitEndpointConfig m' a c j|) +
      (∑ j : Fin (2 ^ (m' + 1)), |splitEndpointConfig m' b c j - init₁ j|) =
      ((2 ^ m' : ℕ) : ℝ) * (b - a) := by
    rw [← Finset.sum_add_distrib]
    have heach : ∀ j : Fin (2 ^ (m' + 1)),
        |init₁ j - splitEndpointConfig m' a c j| +
        |splitEndpointConfig m' b c j - init₁ j| =
        if j.val < 2 ^ m' then b - a else 0 := fun j ↦ by
      dsimp only [init₁, splitEndpointConfig]
      by_cases h1 : j.val < 2 ^ m₁'
      · have h3 : j.val < 2 ^ m' := lt_of_lt_of_le (lt_trans h1 hpow1_lt2) hpow_le
        simp [h1, h3, abs_of_nonneg (sub_nonneg.mpr hab)]
      · by_cases h2 : j.val < 2 ^ (m₁' + 1)
        · have h3 : j.val < 2 ^ m' := lt_of_lt_of_le h2 hpow_le
          simp [h1, h2, h3, abs_of_nonneg (sub_nonneg.mpr hab)]
        · by_cases h3 : j.val < 2 ^ m'
          · simp [h1, h2, h3, abs_of_nonneg (sub_nonneg.mpr hab)]
          · simp [h1, h2, h3]
    simp_rw [heach, sum_const_filter_lt_pow]
  exact ⟨q₀₁, hq₀₁, by linarith⟩

private theorem serve_splitEndpoint_right {m₂' m' n₂ : ℕ} (hm₂_lt : m₂' < m')
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {X₂ : Fin n₂ → ℝ}
    {q₂ : Fin (n₂ + 1) → Fin (2 ^ (m₂' + 1)) → ℝ}
    (hq₂ : ValidKServerScheduleOn (2 ^ (m₂' + 1)) n₂ b c
      (splitEndpointConfig m₂' b c) X₂ q₂)
    (hq₂_cost : kServerScheduleCostTo (2 ^ (m₂' + 1)) n₂ q₂
      (splitEndpointConfig m₂' b c) ≤ (c - b) * ((2 ^ (m₂' + 2) : ℕ) : ℝ)) :
    ∃ q₂'' : Fin (n₂ + 1) → Fin (2 ^ (m' + 1)) → ℝ,
      ValidKServerScheduleOn (2 ^ (m' + 1)) n₂ a c
        (splitEndpointConfig m' a b) X₂ q₂'' ∧
      kServerScheduleCostTo (2 ^ (m' + 1)) n₂ q₂'' (splitEndpointConfig m' a c) ≤
        ((2 ^ m' : ℕ) : ℝ) * (c - b) + (c - b) * ((2 ^ (m₂' + 2) : ℕ) : ℝ) := by
  have hac : a ≤ c := le_trans hab hbc
  have hpow_le : 2 ^ (m₂' + 1) ≤ 2 ^ m' := Nat.pow_le_pow_right (by norm_num) (by omega)
  let init₂ : Fin (2 ^ (m' + 1)) → ℝ := fun j ↦
    if j.val < 2 ^ m' then a else if j.val < 2 ^ m' + 2 ^ m₂' then b
    else if j.val < 2 ^ m' + 2 ^ (m₂' + 1) then c else b
  let emb₂ : Fin (2 ^ (m₂' + 1)) ↪ Fin (2 ^ (m' + 1)) :=
    ⟨fun s ↦ ⟨2 ^ m' + s.val, by
        have hpow2 : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
        have := s.isLt; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hfin_emb₂ : (fun s : Fin (2 ^ (m₂' + 1)) ↦ init₂ (emb₂ s)) =
      splitEndpointConfig m₂' b c := by
    ext s; dsimp only [init₂, splitEndpointConfig]
    have hemb_val : (emb₂ s).val = 2 ^ m' + s.val := rfl
    rw [hemb_val]
    have hge : ¬ 2 ^ m' + s.val < 2 ^ m' := by omega
    by_cases hslt : s.val < 2 ^ m₂'
    · simp [hslt]
    · simp [hslt]
  rcases validKServerScheduleOn_embed_servers emb₂ (init := init₂)
      (fun j ↦ by dsimp only [init₂]; split_ifs <;> exact ⟨by linarith, by linarith⟩)
      (fun _ _ ↦ rfl) ⟨by rw [hfin_emb₂]; exact hq₂.1,
        fun i s ↦ ⟨le_trans hab (hq₂.2.1 i s).1, (hq₂.2.1 i s).2⟩, hq₂.2.2⟩ with
    ⟨q₂', hq₂', hq₂'_cost⟩
  rw [hfin_emb₂] at hq₂'_cost
  rcases validKServerScheduleOn_change_init (init := splitEndpointConfig m' a b)
      (fun j ↦ ⟨(splitEndpointConfig_mem_Icc m' hab j).1,
        le_trans (splitEndpointConfig_mem_Icc m' hab j).2 hbc⟩)
      hq₂' (fin := init₂) with
    ⟨q₂'', hq₂'', hq₂''_cost⟩
  have hq₂''_end :=
    validKServerScheduleOn_change_fin q₂'' init₂ (splitEndpointConfig m' a c)
  have hshift_sum2 :
      (∑ j : Fin (2 ^ (m' + 1)), |init₂ j - splitEndpointConfig m' a b j|) +
      (∑ j : Fin (2 ^ (m' + 1)), |splitEndpointConfig m' a c j - init₂ j|) =
      ((2 ^ m' : ℕ) : ℝ) * (c - b) := by
    rw [← Finset.sum_add_distrib]
    have heach : ∀ j : Fin (2 ^ (m' + 1)),
        |init₂ j - splitEndpointConfig m' a b j| +
        |splitEndpointConfig m' a c j - init₂ j| =
        if 2 ^ m' ≤ j.val then c - b else 0 := fun j ↦ by
      dsimp only [init₂, splitEndpointConfig]
      by_cases h0 : j.val < 2 ^ m'
      · simp [h0, not_le.mpr h0]
      · have hge : 2 ^ m' ≤ j.val := Nat.not_lt.mp h0
        simp only [h0, hge, ↓reduceIte]
        split_ifs <;> simp [abs_of_nonneg (sub_nonneg.mpr hbc)]
    simp_rw [heach, sum_const_filter_ge_pow]
  exact ⟨q₂'', hq₂'', by linarith⟩

/-- Interval schedule construction for Section 6.1.2: for `1 ≤ m`, `π ∈ Av_m(231)`, and any
`(231, π)`-avoiding sequence `X : Fin n → ℝ` in `[a, c]^n` in general position, there exists a
`2^m`-server schedule from `splitEndpointConfig (m - 1) a c` to `splitEndpointConfig (m - 1) a c`
of cost at most `(c - a) * 2^{m+1}`. -/
theorem exists_kServerScheduleOn_of_avoids_231_and_pattern {m' n : ℕ}
    (π : Equiv.Perm (Fin (m' + 1))) (hπ : PermAvoidsPattern π pattern231)
    {a c : ℝ} (hac : a ≤ c) {X : Fin n → ℝ} (hX_gp : InGeneralPositionSeq X)
    (hX01 : ∀ i : Fin n, X i ∈ Set.Icc a c)
    (hX231 : SeqAvoidsPattern X pattern231) (hXπ : SeqAvoidsPattern X π) :
    ∃ q : Fin (n + 1) → Fin (2 ^ (m' + 1)) → ℝ,
      ValidKServerScheduleOn (2 ^ (m' + 1)) n a c (splitEndpointConfig m' a c) X q ∧
      kServerScheduleCostTo (2 ^ (m' + 1)) n q (splitEndpointConfig m' a c) ≤
        (c - a) * ((2 ^ (m' + 2) : ℕ) : ℝ) := by
  have hind : ∀ (s m' n : ℕ) (π : Equiv.Perm (Fin (m' + 1)))
      (hπ : PermAvoidsPattern π pattern231) {a c : ℝ} (hac : a ≤ c) {X : Fin n → ℝ}
      (hX_gp : InGeneralPositionSeq X) (hX01 : ∀ i : Fin n, X i ∈ Set.Icc a c)
      (hX231 : SeqAvoidsPattern X pattern231) (hXπ : SeqAvoidsPattern X π),
      n + m' ≤ s →
      ∃ q : Fin (n + 1) → Fin (2 ^ (m' + 1)) → ℝ,
        ValidKServerScheduleOn (2 ^ (m' + 1)) n a c (splitEndpointConfig m' a c) X q ∧
        kServerScheduleCostTo (2 ^ (m' + 1)) n q (splitEndpointConfig m' a c) ≤
          (c - a) * ((2 ^ (m' + 2) : ℕ) : ℝ) := by
    intro s; induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro m' n π hπ a c hac X hX_gp hX01 hX231 hXπ hsum_le
      rcases n with _ | r
      · refine ⟨fun _ ↦ splitEndpointConfig m' a c,
          validKServerScheduleOn_zero (splitEndpointConfig_mem_Icc m' hac) X, ?_⟩
        simp only [kServerScheduleCostTo_def, kServerScheduleCost_def, sub_self, abs_zero,
          Finset.sum_const_zero, add_zero]
        exact mul_nonneg (sub_nonneg.mpr hac) (Nat.cast_nonneg _)
      · rcases eq_or_lt_of_le hac with rfl | hac_lt
        · refine ⟨fun _ ↦ splitEndpointConfig m' a a,
            ⟨rfl, fun _ j ↦ splitEndpointConfig_mem_Icc m' le_rfl j,
              fun i ↦ ⟨0, by
                have := le_antisymm (hX01 i).2 (hX01 i).1
                simp [splitEndpointConfig, this]⟩⟩,
            by simp only [kServerScheduleCostTo_def, kServerScheduleCost_def,
              splitEndpointConfig, sub_self, abs_zero, Finset.sum_const_zero, add_zero,
              zero_mul, le_refl]⟩
        · rcases exists_perm231_decomp π hπ with
              ⟨m₁, m₂, hm_eq, α, β, hα_av, hβ_av, hp0_eq, hα_eq, hβ_eq⟩
          rcases exists_decomp_of_avoids_231 hX231 with
            ⟨n₁, n₂, hn_eq, hX₁_le, hX₂_ge, hX₁_av, hX₂_av⟩
          let b : ℝ := X 0; have hb_mem : b ∈ Set.Icc a c := hX01 0
          let X₁ : Fin n₁ → ℝ := fun u ↦ X ⟨1 + u.val, by omega⟩
          let X₂ : Fin n₂ → ℝ := fun v ↦ X ⟨1 + n₁ + v.val, by omega⟩
          have hX₁_gp : InGeneralPositionSeq X₁ := fun u₁ u₂ hu ↦ by
            have := congrArg Fin.val (hX_gp hu); dsimp at this; exact Fin.ext (by omega)
          have hX₂_gp : InGeneralPositionSeq X₂ := fun v₁ v₂ hv ↦ by
            have := congrArg Fin.val (hX_gp hv); dsimp at this; exact Fin.ext (by omega)
          have hX₁_mem : ∀ u, X₁ u ∈ Set.Icc a b := fun u ↦ ⟨(hX01 _).1, hX₁_le u⟩
          have hX₂_mem : ∀ v, X₂ v ∈ Set.Icc b c := fun v ↦ ⟨hX₂_ge v, (hX01 _).2⟩
          have hX_cast :
              SeqAvoidsPattern (fun i : Fin (1 + n₁ + n₂) ↦ X (i.cast hn_eq)) π := by
            rintro ⟨ι, hι⟩; apply hXπ
            exact ⟨ι.trans (OrderEmbedding.ofStrictMono
              (fun i : Fin (1 + n₁ + n₂) ↦ i.cast hn_eq) (fun _ _ h ↦ h)), hι⟩
          have hX₁_π : SeqAvoidsPattern X₁ π := by
            rintro ⟨ι, hι⟩; apply hXπ
            exact ⟨ι.trans (OrderEmbedding.ofStrictMono (fun u : Fin n₁ ↦ ⟨1 + u.val, by omega⟩)
              (fun _ _ h ↦ Fin.mk_lt_mk.mpr (by omega))), hι⟩
          have hX₂_π : SeqAvoidsPattern X₂ π := by
            rintro ⟨ι, hι⟩; apply hXπ
            exact ⟨ι.trans (OrderEmbedding.ofStrictMono
              (fun v : Fin n₂ ↦ ⟨1 + n₁ + v.val, by omega⟩)
              (fun _ _ h ↦ Fin.mk_lt_mk.mpr (by omega))), hι⟩
          have hor := avoids_left_or_right_of_avoids_perm231 hm_eq hp0_eq hα_eq hβ_eq
            (fun _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val (hX_gp hij)))
            hX₁_le hX₂_ge hX_cast
          rcases hor with hX₁_α | hX₂_β
          · rcases m₁ with _ | m₁'
            · exact absurd
                ⟨OrderEmbedding.ofStrictMono Fin.elim0 (fun u ↦ Fin.elim0 u), fun u ↦ Fin.elim0 u⟩
                hX₁_α
            · rcases ih (n₁ + m₁') (by omega) m₁' n₁ α hα_av
                  hb_mem.1 hX₁_gp hX₁_mem hX₁_av hX₁_α le_rfl with ⟨q₁, hq₁, hq₁_cost⟩
              rcases serve_splitEndpoint_left (by omega : m₁' < m')
                  hb_mem.1 hb_mem.2 hq₁ hq₁_cost with ⟨q₀₁, hq₀₁, hq₀₁_cost⟩
              rcases ih (n₂ + m') (by omega) m' n₂ π hπ
                  hb_mem.2 hX₂_gp hX₂_mem hX₂_av hX₂_π le_rfl with ⟨q₂, hq₂, hq₂_cost⟩
              have hq₂_ac : ValidKServerScheduleOn (2 ^ (m' + 1)) n₂ a c
                  (splitEndpointConfig m' b c) X₂ q₂ :=
                ⟨hq₂.1, fun i j ↦ ⟨le_trans hb_mem.1 (hq₂.2.1 i j).1, (hq₂.2.1 i j).2⟩, hq₂.2.2⟩
              rcases avoids231_concat_split hn_eq hq₀₁ hq₂_ac
                  (fin := splitEndpointConfig m' a c) with ⟨qFinal, hqFinal, hqFinal_cost⟩
              have hq₂_end := validKServerScheduleOn_change_fin q₂
                (splitEndpointConfig m' b c) (splitEndpointConfig m' a c)
              have hshift_back :
                  (∑ j : Fin (2 ^ (m' + 1)),
                    |splitEndpointConfig m' a c j - splitEndpointConfig m' b c j|) =
                  ((2 ^ m' : ℕ) : ℝ) * (b - a) := by
                have heach : ∀ j : Fin (2 ^ (m' + 1)),
                    |splitEndpointConfig m' a c j - splitEndpointConfig m' b c j| =
                    if j.val < 2 ^ m' then b - a else 0 := fun j ↦ by
                  dsimp only [splitEndpointConfig]; split_ifs
                  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb_mem.1)]
                  · simp
                simp_rw [heach, sum_const_filter_lt_pow]
              refine ⟨qFinal, hqFinal, ?_⟩
              have hpow_m₁ : ((2 ^ (m₁' + 2) : ℕ) : ℝ) ≤ ((2 ^ (m' + 1) : ℕ) : ℝ) := by
                exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : m₁' + 2 ≤ m' + 1)
              have h1 := mul_le_mul_of_nonneg_left hpow_m₁ (sub_nonneg.mpr hb_mem.1)
              have hpow_tot := two_pow_sum_three m'
              calc kServerScheduleCostTo (2 ^ (m' + 1)) (r + 1) qFinal
                    (splitEndpointConfig m' a c)
                _ ≤ ((2 ^ m' : ℕ) : ℝ) * (b - a) +
                      (b - a) * ((2 ^ (m₁' + 2) : ℕ) : ℝ) +
                      (c - b) * ((2 ^ (m' + 2) : ℕ) : ℝ) +
                      ((2 ^ m' : ℕ) : ℝ) * (b - a) := by linarith
                _ ≤ (b - a) * (((2 ^ m' : ℕ) : ℝ) + ((2 ^ (m' + 1) : ℕ) : ℝ) +
                      ((2 ^ m' : ℕ) : ℝ)) +
                      (c - b) * ((2 ^ (m' + 2) : ℕ) : ℝ) := by linarith
                _ = (c - a) * ((2 ^ (m' + 2) : ℕ) : ℝ) := by rw [hpow_tot]; ring
          · rcases m₂ with _ | m₂'
            · exact absurd
                ⟨OrderEmbedding.ofStrictMono Fin.elim0 (fun v ↦ Fin.elim0 v), fun v ↦ Fin.elim0 v⟩
                hX₂_β
            · rcases ih (n₁ + m') (by omega) m' n₁ π hπ
                  hb_mem.1 hX₁_gp hX₁_mem hX₁_av hX₁_π le_rfl with ⟨q₁, hq₁, hq₁_cost⟩
              have hq₁_ac : ValidKServerScheduleOn (2 ^ (m' + 1)) n₁ a c
                  (splitEndpointConfig m' a b) X₁ q₁ :=
                ⟨hq₁.1, fun i j ↦ ⟨(hq₁.2.1 i j).1, le_trans (hq₁.2.1 i j).2 hb_mem.2⟩, hq₁.2.2⟩
              rcases validKServerScheduleOn_prepend (init := splitEndpointConfig m' a c)
                  (init₁ := splitEndpointConfig m' a b)
                  (fin := splitEndpointConfig m' a b) (x₀ := b)
                  (splitEndpointConfig_mem_Icc m' hac)
                  ⟨⟨2 ^ m', Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)⟩,
                    by simp [splitEndpointConfig]⟩ hq₁_ac with ⟨hq₀₁, hq₀₁_cost⟩
              have hshift_pre :
                  (∑ j : Fin (2 ^ (m' + 1)),
                    |splitEndpointConfig m' a b j - splitEndpointConfig m' a c j|) =
                  ((2 ^ m' : ℕ) : ℝ) * (c - b) := by
                have heach : ∀ j : Fin (2 ^ (m' + 1)),
                    |splitEndpointConfig m' a b j - splitEndpointConfig m' a c j| =
                    if 2 ^ m' ≤ j.val then c - b else 0 := fun j ↦ by
                  dsimp only [splitEndpointConfig]
                  by_cases hlt : j.val < 2 ^ m'
                  · simp [hlt, not_le.mpr hlt]
                  · have hge : 2 ^ m' ≤ j.val := Nat.not_lt.mp hlt
                    simp [hlt, hge, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb_mem.2)]
                simp_rw [heach, sum_const_filter_ge_pow]
              rcases ih (n₂ + m₂') (by omega) m₂' n₂ β hβ_av
                  hb_mem.2 hX₂_gp hX₂_mem hX₂_av hX₂_β le_rfl with ⟨q₂, hq₂, hq₂_cost⟩
              rcases serve_splitEndpoint_right (by omega : m₂' < m')
                  hb_mem.1 hb_mem.2 hq₂ hq₂_cost with ⟨q₂'', hq₂'', hq₂''_cost⟩
              rcases avoids231_concat_split hn_eq hq₀₁ hq₂''
                  (fin := splitEndpointConfig m' a c) with ⟨qFinal, hqFinal, hqFinal_cost⟩
              refine ⟨qFinal, hqFinal, ?_⟩
              have hpow_m₂ : ((2 ^ (m₂' + 2) : ℕ) : ℝ) ≤ ((2 ^ (m' + 1) : ℕ) : ℝ) := by
                exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : m₂' + 2 ≤ m' + 1)
              have h2 := mul_le_mul_of_nonneg_left hpow_m₂ (sub_nonneg.mpr hb_mem.2)
              have hpow_tot := two_pow_sum_three m'
              calc kServerScheduleCostTo (2 ^ (m' + 1)) (r + 1) qFinal
                    (splitEndpointConfig m' a c)
                _ ≤ ((2 ^ m' : ℕ) : ℝ) * (c - b) +
                      (b - a) * ((2 ^ (m' + 2) : ℕ) : ℝ) +
                      (c - b) * ((2 ^ (m₂' + 2) : ℕ) : ℝ) +
                      ((2 ^ m' : ℕ) : ℝ) * (c - b) := by linarith
                _ ≤ (b - a) * ((2 ^ (m' + 2) : ℕ) : ℝ) +
                      (c - b) * (((2 ^ m' : ℕ) : ℝ) + ((2 ^ (m' + 1) : ℕ) : ℝ) +
                        ((2 ^ m' : ℕ) : ℝ)) := by linarith
                _ = (c - a) * ((2 ^ (m' + 2) : ℕ) : ℝ) := by rw [hpow_tot]; ring
  exact hind (n + m') m' n π hπ hac hX_gp hX01 hX231 hXπ le_rfl

/-- **Theorem `p:k-server-sep-subclasses-ind`**: for `1 ≤ m`, `π ∈ Av_m(231)`, and any
`(231, π)`-avoiding request sequence `X : Fin n → ℝ` in `[0, 1]^n` in general position,
`OPT_{2^{m+1}}(X) ≤ 2^{m+2}`. -/
theorem kServerOpt_le_of_avoids231_and_pattern {m n : ℕ} (hm : 1 ≤ m)
    (π : Equiv.Perm (Fin m)) (hπ : PermAvoidsPattern π pattern231)
    {X : Fin n → ℝ} (hX_gp : InGeneralPositionSeq X)
    (hX01 : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hX231 : SeqAvoidsPattern X pattern231) (hXπ : SeqAvoidsPattern X π) :
    kServerOpt (2 ^ (m + 1)) n X ≤ ((2 ^ (m + 2) : ℕ) : ℝ) := by
  rcases m with _ | m'
  · omega
  · rcases exists_kServerScheduleOn_of_avoids_231_and_pattern π hπ zero_le_one hX_gp hX01
        hX231 hXπ with ⟨q, hq, hq_cost⟩
    rcases validKServerScheduleOn_change_init (init := fun _ ↦ 0)
        (fun _ ↦ ⟨le_rfl, zero_le_one⟩) hq (fin := splitEndpointConfig m' 0 1) with
      ⟨p, hp, hp_cost⟩
    have hshift :
        (∑ j : Fin (2 ^ (m' + 1)), |splitEndpointConfig m' 0 1 j - 0|) = ((2 ^ m' : ℕ) : ℝ) := by
      have heach : ∀ j : Fin (2 ^ (m' + 1)),
          |splitEndpointConfig m' 0 1 j - 0| = if 2 ^ m' ≤ j.val then 1 else 0 := fun j ↦ by
        dsimp only [splitEndpointConfig]
        by_cases hlt : j.val < 2 ^ m'
        · simp [hlt, not_le.mpr hlt]
        · simp [hlt, Nat.not_lt.mp hlt]
      simp_rw [heach, sum_const_filter_ge_pow, mul_one]
    have hopt_small := kServerOpt_le_of_on_unit (splitEndpointConfig m' 0 1) hp
    have hle_srv : kServerOpt (2 ^ (m' + 1 + 1)) n X ≤ kServerOpt (2 ^ (m' + 1)) n X :=
      kServerOpt_le_of_le_servers (Nat.one_le_pow _ _ (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) hX01
    have hpow_le : ((2 ^ (m' + 2) : ℕ) : ℝ) + ((2 ^ m' : ℕ) : ℝ) ≤
        ((2 ^ (m' + 1 + 2) : ℕ) : ℝ) := by
      have hnat : 2 ^ (m' + 2) + 2 ^ m' ≤ 2 ^ (m' + 1 + 2) := by
        have h1 : 2 ^ (m' + 2) = 4 * 2 ^ m' := by ring
        have h2 : 2 ^ (m' + 1 + 2) = 8 * 2 ^ m' := by ring
        omega
      exact_mod_cast hnat
    linarith

/-! ### 2. $t$-Separable Inputs (Section 6.1.3, Theorem `p:k-server-sep-ub`) -/

/-- Endpoint server configuration on `[a, b]` in Section 6.1.3: `2^{ℓ-1}` servers at `a` and
`2^{ℓ-1}` servers at `b` (or a single server at `a` when `ℓ = 0`). -/
def sepEndpointConfig (ℓ : ℕ) (a b : ℝ) : Fin (2 ^ ℓ) → ℝ :=
  fun j ↦ if j.val < 2 ^ (ℓ - 1) then a else b

theorem sepEndpointConfig_def (ℓ : ℕ) (a b : ℝ) :
    sepEndpointConfig ℓ a b = fun j ↦ if j.val < 2 ^ (ℓ - 1) then a else b := rfl

/-- Upper-bound function `g_ℓ(n) = 2^{ℓ+2}(t + 1) n^{1/(ℓ+1)} + 3 · 2^ℓ (t + 1)` from
Lemma `p:k-server-sep-ub-ind2`. -/
noncomputable def gSepBound (t ℓ n : ℕ) : ℝ :=
  ((2 ^ (ℓ + 2) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) *
    (n : ℝ) ^ ((1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ)) +
  3 * ((2 ^ ℓ : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)

theorem gSepBound_def (t ℓ n : ℕ) :
    gSepBound t ℓ n =
      ((2 ^ (ℓ + 2) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) *
        (n : ℝ) ^ ((1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ)) +
      3 * ((2 ^ ℓ : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) := rfl

/-- Upper-bound function `f_ℓ(n, p) = 2^ℓ (t + 1) (n/p + 1) + φ_{g_{ℓ-1}}(n, p)` from
Lemma `p:k-server-sep-ub-ind1`. -/
noncomputable def fSepBound (t ℓ n p : ℕ) : ℝ :=
  ((2 ^ ℓ : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) * ((n : ℝ) / (p : ℝ) + 1) +
    phiWeightedBound (gSepBound t (ℓ - 1)) n p

theorem fSepBound_def (t ℓ n p : ℕ) :
    fSepBound t ℓ n p =
      ((2 ^ ℓ : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) * ((n : ℝ) / (p : ℝ) + 1) +
        phiWeightedBound (gSepBound t (ℓ - 1)) n p := rfl

private theorem gSepBound_nonneg (t ℓ n : ℕ) : 0 ≤ gSepBound t ℓ n := by
  dsimp only [gSepBound]; positivity

private theorem sepEndpointConfig_mem_Icc (ℓ : ℕ) {a b : ℝ} (hab : a ≤ b) (j : Fin (2 ^ ℓ)) :
    sepEndpointConfig ℓ a b j ∈ Set.Icc a b := by
  dsimp only [sepEndpointConfig]; split_ifs; exacts [⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩]

private theorem exists_nonTrivial_block_decomp {t n : ℕ} {X : Fin n → ℝ}
    (hX : IsKSeparableSeq t X) (hn : 2 ≤ n) :
    ∃ (u : ℕ) (_ : 2 ≤ u) (_ : u ≤ t) (π : Equiv.Perm (Fin u)) (m : Fin u → ℕ)
      (hm : ∑ i : Fin u, m i = n),
      (∀ i : Fin u, IsKSeparableSeq t (seqBlock X m hm i)) ∧
      (∀ (i j : Fin u) (a : Fin (m i)) (b : Fin (m j)),
        π i < π j → seqBlock X m hm i a < seqBlock X m hm j b) := by
  rcases hX with ⟨σ, hσ, hord⟩
  induction hσ with
  | one _ => omega
  | @inflate u hu1 hut π m ρ hρ ih =>
    by_cases hu2 : 2 ≤ u
    · refine ⟨u, hu2, hut, π, m, rfl, fun i ↦ ⟨ρ i, hρ i, fun a b ↦ ?_⟩, fun i j a b hij ↦ ?_⟩
      · rw [seqBlock_apply, seqBlock_apply, hord]; dsimp only
        simp only [Fin.cast_eq_self, Nat.cast_lt, permInflation_apply_sigma,
          Nat.add_lt_add_iff_left]
      · rw [seqBlock_apply, seqBlock_apply, hord]; dsimp only
        simp only [Fin.cast_eq_self, Nat.cast_lt, permInflation_apply_sigma]
        let a' : Fin (m (π.symm (π i))) :=
          ⟨(ρ i a).val, by rw [Equiv.symm_apply_apply]; exact (ρ i a).isLt⟩
        have h1 := blockOffset_add_lt_sum (fun j ↦ m (π.symm j)) (π i) a'
        have h2 : blockOffset (fun j ↦ m (π.symm j)) (π i) + m (π.symm (π i)) ≤
            blockOffset (fun j ↦ m (π.symm j)) (π j) := blockOffset_le_of_lt _ hij
        simp only [Equiv.symm_apply_apply] at h2
        have hlt : blockOffset (fun j ↦ m (π.symm j)) (π i) + (ρ i a).val <
            blockOffset (fun j ↦ m (π.symm j)) (π j) :=
          lt_of_lt_of_le (Nat.add_lt_add_left (ρ i a).isLt _) h2
        omega
    · have hu_eq : u = 1 := by omega
      subst hu_eq; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hn
      rcases ih 0 (X := fun a : Fin (m 0) ↦ X (sigmaFinEquiv m ⟨0, a⟩)) hn (fun a b ↦ by
          rw [hord]; dsimp only
          simp only [Nat.cast_lt, permInflation_apply_sigma, Nat.add_lt_add_iff_left]) with
        ⟨u', hu2', hut', π', m', hm', hblock_sep', hblock_ord'⟩
      have hm'' : ∑ i : Fin u', m' i = ∑ i : Fin 1, m i := by
        simpa [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using hm'
      have hseq_eq : ∀ j : Fin u',
          seqBlock (fun a : Fin (m 0) ↦ X (sigmaFinEquiv m ⟨0, a⟩)) m' hm' j =
            seqBlock X m' hm'' j := fun j ↦ funext fun r ↦ by
        simp only [seqBlock_apply]; congr 1; apply Fin.ext
        have h0 : blockOffset m 0 = 0 := blockOffset_zero m
        rw [sigmaFinEquiv_val, h0, zero_add, Fin.val_cast, Fin.val_cast]
      refine ⟨u', hu2', hut', π', m', hm'', fun j ↦ ?_, fun i j a b hij ↦ ?_⟩
      · rw [← hseq_eq j]; exact hblock_sep' j
      · rw [← hseq_eq i, ← hseq_eq j]; exact hblock_ord' i j a b hij

private theorem blockOffset_succ_eq {u : ℕ} (m : Fin (u + 1) → ℕ) (i : Fin u) :
    blockOffset m i.succ = m 0 + blockOffset (fun j : Fin u ↦ m j.succ) i := by
  rcases i with ⟨iv, hiv⟩
  induction iv with
  | zero =>
    have hIio1 : Finset.Iio (⟨0, hiv⟩ : Fin u).succ = {0} := by
      ext x; simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff,
        Fin.val_succ, Fin.val_zero]; omega
    have hIio0 : Finset.Iio (⟨0, hiv⟩ : Fin u) = ∅ := by
      ext x; simp only [Finset.mem_Iio, Finset.notMem_empty, Fin.lt_def, Nat.not_lt_zero]
    simp only [blockOffset_def, hIio1, hIio0, Finset.sum_singleton, Finset.sum_empty, add_zero]
  | succ k ih =>
    have hstep1 : Finset.Iio (⟨k + 1, hiv⟩ : Fin u).succ =
        insert ⟨k + 1, by omega⟩ (Finset.Iio (⟨k, by omega⟩ : Fin u).succ) := by
      ext x; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff,
        Fin.val_succ]; omega
    have hstep2 : Finset.Iio (⟨k + 1, hiv⟩ : Fin u) =
        insert ⟨k, by omega⟩ (Finset.Iio ⟨k, by omega⟩) := by
      ext x; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
    simp only [blockOffset_def] at ih ⊢
    rw [hstep1, Finset.sum_insert (by simp), ih (by omega),
      hstep2, Finset.sum_insert (by simp)]
    simp only [Fin.succ_mk]; omega

private theorem concat_seqBlocks {K : ℕ} :
    ∀ {u n : ℕ} (m : Fin u → ℕ) (hm : ∑ i : Fin u, m i = n) {a b : ℝ} {cfg : Fin K → ℝ}
      (_hcfg : ∀ j, cfg j ∈ Set.Icc a b) {X : Fin n → ℝ}
      (pBlock : ∀ i : Fin u, Fin (m i + 1) → Fin K → ℝ)
      (_hpBlock : ∀ i : Fin u,
        ValidKServerScheduleOn K (m i) a b cfg (seqBlock X m hm i) (pBlock i))
      (costBlock : Fin u → ℝ)
      (_hcostBlock : ∀ i : Fin u, kServerScheduleCostTo K (m i) (pBlock i) cfg ≤ costBlock i),
      ∃ p : Fin (n + 1) → Fin K → ℝ,
        ValidKServerScheduleOn K n a b cfg X p ∧
        kServerScheduleCostTo K n p cfg ≤ ∑ i : Fin u, costBlock i
  | 0, n, m, hm, _, _, cfg, hcfg, X, _, _, _, _ => by
    have hn0 : n = 0 := by simp at hm; exact hm.symm
    subst hn0; exact ⟨fun _ ↦ cfg, validKServerScheduleOn_zero hcfg X,
      by simp only [kServerScheduleCostTo_def, kServerScheduleCost_def, Fin.sum_univ_zero,
        sub_self, abs_zero, Finset.sum_const_zero, add_zero, le_rfl]⟩
  | u + 1, n, m, hm, a, b, cfg, hcfg, X, pBlock, hpBlock, costBlock, hcostBlock => by
    have hm_split : m 0 + ∑ i : Fin u, m i.succ = n := by rw [← Fin.sum_univ_succ]; exact hm
    let nTail := ∑ i : Fin u, m i.succ
    let XTail : Fin nTail → ℝ := fun r ↦ X ⟨m 0 + r.val, by omega⟩
    have htail_block : ∀ (i : Fin u) (r : Fin (m i.succ)),
        seqBlock XTail (fun j : Fin u ↦ m j.succ) rfl i r =
          seqBlock X m hm i.succ r := fun i r ↦ by
      simp only [seqBlock_apply, XTail]; congr 1; ext
      simp only [Fin.val_cast, sigmaFinEquiv_val, blockOffset_succ_eq]; omega
    rcases concat_seqBlocks (fun j : Fin u ↦ m j.succ) rfl hcfg (X := XTail)
        (fun i ↦ pBlock i.succ) (fun i ↦ by rw [funext (htail_block i)]; exact hpBlock i.succ)
        (fun i ↦ costBlock i.succ) (fun i ↦ hcostBlock i.succ) with ⟨pTail, hpTail, hcostTail⟩
    rcases validKServerScheduleOn_concat (hpBlock 0) hpTail (fin := cfg) with
      ⟨pComb, hpComb, hcostComb⟩
    have hX_app : ∀ r : Fin (m 0 + nTail),
        Fin.append (seqBlock X m hm 0) XTail r = X (r.cast hm_split) := by
      intro r; by_cases hr : r.val < m 0
      · have hr' : r = Fin.castAdd nTail ⟨r.val, hr⟩ := by ext; simp
        conv_lhs => rw [hr', Fin.append_left]
        simp only [seqBlock_apply]; congr 1; ext
        have h0 : blockOffset m 0 = 0 := blockOffset_zero m
        simp only [Fin.val_cast, sigmaFinEquiv_val, h0, zero_add]
      · have hr2 : r.val - m 0 < nTail := by omega
        have hr' : r = Fin.natAdd (m 0) ⟨r.val - m 0, hr2⟩ := by ext; simp; omega
        conv_lhs => rw [hr', Fin.append_right]
        dsimp only [XTail]; congr 1; ext; dsimp; omega
    rcases validKServerScheduleOn_congr_len hm_split hX_app ⟨pComb, hpComb, le_rfl⟩ with
      ⟨pFinal, hpFinal, hcostFinal⟩
    refine ⟨pFinal, hpFinal, ?_⟩; rw [Fin.sum_univ_succ]; have h0 := hcostBlock 0; linarith

private theorem disjoint_subintervals_sum_le {u : ℕ} (S : Finset (Fin u))
    (π : Equiv.Perm (Fin u)) (ai bi : Fin u → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ i ∈ S, a ≤ ai i ∧ ai i ≤ bi i ∧ bi i ≤ b)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, π i < π j → bi i < ai j) :
    (∑ i ∈ S, (bi i - ai i)) ≤ b - a := by
  induction hcard : S.card generalizing S b with
  | zero => have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard; subst hS0; simp [sub_nonneg.mpr hab]
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases Finset.exists_mem_eq_sup' hne π with ⟨imax, himax_mem, himax_eq⟩
    have hmax_ge : ∀ j ∈ S, π j ≤ π imax := fun j hj ↦ by
      have hle := Finset.le_sup' π hj; rw [himax_eq] at hle; exact hle
    let S' := S.erase imax; have himax_bounds := hmem imax himax_mem
    have hsub_ih : (∑ j ∈ S', (bi j - ai j)) ≤ ai imax - a := by
      refine ih S' himax_bounds.1 (fun j hj ↦ ?_) (fun j hj k hk hjk ↦ ?_)
        (by rw [Finset.card_erase_of_mem himax_mem]; omega)
      · have hj_in : j ∈ S := Finset.mem_of_mem_erase hj
        have hlt : π j < π imax := lt_of_le_of_ne (hmax_ge j hj_in) fun h ↦
          Finset.ne_of_mem_erase hj (π.injective h)
        exact ⟨(hmem j hj_in).1, (hmem j hj_in).2.1, le_of_lt (hsep j hj_in imax himax_mem hlt)⟩
      · exact hsep j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) hjk
    rw [← Finset.add_sum_erase S (fun i ↦ bi i - ai i) himax_mem]; linarith

private theorem serve_small_block_lower {t ℓ' p m_i : ℕ} (hi : m_i ≤ p)
    {a b ai_i bi_i c_hi : ℝ} (hab : a ≤ b) (hai_a : a ≤ ai_i) (habi : ai_i ≤ bi_i)
    (hb_hi : bi_i ≤ c_hi) (hci_b : c_hi ≤ b) {Xi : Fin m_i → ℝ}
    {q0 : Fin (m_i + 1) → Fin (2 ^ ℓ') → ℝ}
    (hq0 : ValidKServerScheduleOn (2 ^ ℓ') m_i ai_i bi_i (sepEndpointConfig ℓ' ai_i bi_i) Xi q0)
    (hq0_cost : kServerScheduleCostTo (2 ^ ℓ') m_i q0 (sepEndpointConfig ℓ' ai_i bi_i) ≤
      (bi_i - ai_i) * gSepBound t ℓ' m_i) :
    ∃ qi : Fin (m_i + 1) → Fin (2 ^ (ℓ' + 1)) → ℝ,
      ValidKServerScheduleOn (2 ^ (ℓ' + 1)) m_i a b (sepEndpointConfig (ℓ' + 1) a b) Xi qi ∧
      kServerScheduleCostTo (2 ^ (ℓ' + 1)) m_i qi (sepEndpointConfig (ℓ' + 1) a b) ≤
        ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * (c_hi - a) +
          (bi_i - ai_i) * phiWeightedBound (gSepBound t ℓ') m_i p := by
  let mid : Fin (2 ^ (ℓ' + 1)) → ℝ := fun j ↦
    if hj : j.val < 2 ^ ℓ' then sepEndpointConfig ℓ' ai_i bi_i ⟨j.val, hj⟩ else b
  let embL : Fin (2 ^ ℓ') ↪ Fin (2 ^ (ℓ' + 1)) :=
    ⟨fun s ↦ ⟨s.val, Nat.lt_of_lt_of_le s.isLt
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ ℓ'))⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hmid_emb : (fun s : Fin (2 ^ ℓ') ↦ mid (embL s)) = sepEndpointConfig ℓ' ai_i bi_i := by
    ext s; dsimp only [mid]
    rw [dite_eq_left (by dsimp [embL]; exact s.isLt)]; rfl
  rcases validKServerScheduleOn_embed_servers embL (init := mid)
      (fun j ↦ by
        dsimp only [mid]; split_ifs with hj
        · have hm := sepEndpointConfig_mem_Icc ℓ' habi ⟨j.val, hj⟩
          exact ⟨le_trans hai_a hm.1, le_trans hm.2 (le_trans hb_hi hci_b)⟩
        · exact ⟨hab, le_rfl⟩)
      (fun _ _ ↦ rfl) ⟨by rw [hmid_emb]; exact hq0.1,
        fun r s ↦ ⟨le_trans hai_a (hq0.2.1 r s).1,
          le_trans (hq0.2.1 r s).2 (le_trans hb_hi hci_b)⟩, hq0.2.2⟩ with ⟨q0', hq0', hq0'_cost⟩
  rw [hmid_emb] at hq0'_cost
  rcases validKServerScheduleOn_change_init (sepEndpointConfig_mem_Icc (ℓ' + 1) hab)
      hq0' (fin := mid) with ⟨q0'', hq0'', hq0''_cost⟩
  have hq0''_end := validKServerScheduleOn_change_fin q0'' mid (sepEndpointConfig (ℓ' + 1) a b)
  simp_rw [abs_sub_comm (sepEndpointConfig (ℓ' + 1) a b _)] at hq0''_end
  have hshift_L :
      (∑ j : Fin (2 ^ (ℓ' + 1)), |mid j - sepEndpointConfig (ℓ' + 1) a b j|) ≤
        ((2 ^ ℓ' : ℕ) : ℝ) * (c_hi - a) := by
    have heach : ∀ j : Fin (2 ^ (ℓ' + 1)),
        |mid j - sepEndpointConfig (ℓ' + 1) a b j| ≤
          if j.val < 2 ^ ℓ' then c_hi - a else 0 := fun j ↦ by
      dsimp only [mid]
      by_cases hj : j.val < 2 ^ ℓ'
      · have hm := sepEndpointConfig_mem_Icc ℓ' habi ⟨j.val, hj⟩
        have hsep_ab : sepEndpointConfig (ℓ' + 1) a b j = a := by
          dsimp only [sepEndpointConfig]; simp [hj]
        rw [dite_eq_left hj, hsep_ab, ite_eq_left hj,
          abs_of_nonneg (sub_nonneg.mpr (le_trans hai_a hm.1))]
        linarith [hm.2, hb_hi]
      · have hsep_ab : sepEndpointConfig (ℓ' + 1) a b j = b := by
          dsimp only [sepEndpointConfig]; simp [hj]
        rw [dite_eq_right hj, hsep_ab, sub_self, abs_zero, ite_eq_right hj]
    exact le_trans (Finset.sum_le_sum fun j _ ↦ heach j) (le_of_eq (sum_const_filter_lt_pow ℓ' _))
  have hphi_i := le_phiWeightedBound_self (gSepBound t ℓ') hi
  have h2pow_eq : 2 * ((2 ^ ℓ' : ℕ) : ℝ) = ((2 ^ (ℓ' + 1) : ℕ) : ℝ) := by
    have : 2 * 2 ^ ℓ' = 2 ^ (ℓ' + 1) := by ring
    exact_mod_cast this
  refine ⟨q0'', hq0'', ?_⟩
  have hmul_phi := mul_le_mul_of_nonneg_left hphi_i (sub_nonneg.mpr habi)
  nlinarith

private theorem serve_small_block_upper {t ℓ' p m_i : ℕ} (hi : m_i ≤ p)
    {a b ai_i bi_i c_lo : ℝ} (hab : a ≤ b) (ha_lo : a ≤ c_lo) (hlo_ai : c_lo ≤ ai_i)
    (habi : ai_i ≤ bi_i) (hbi_b : bi_i ≤ b) {Xi : Fin m_i → ℝ}
    {q0 : Fin (m_i + 1) → Fin (2 ^ ℓ') → ℝ}
    (hq0 : ValidKServerScheduleOn (2 ^ ℓ') m_i ai_i bi_i (sepEndpointConfig ℓ' ai_i bi_i) Xi q0)
    (hq0_cost : kServerScheduleCostTo (2 ^ ℓ') m_i q0 (sepEndpointConfig ℓ' ai_i bi_i) ≤
      (bi_i - ai_i) * gSepBound t ℓ' m_i) :
    ∃ qi : Fin (m_i + 1) → Fin (2 ^ (ℓ' + 1)) → ℝ,
      ValidKServerScheduleOn (2 ^ (ℓ' + 1)) m_i a b (sepEndpointConfig (ℓ' + 1) a b) Xi qi ∧
      kServerScheduleCostTo (2 ^ (ℓ' + 1)) m_i qi (sepEndpointConfig (ℓ' + 1) a b) ≤
        ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * (b - c_lo) +
          (bi_i - ai_i) * phiWeightedBound (gSepBound t ℓ') m_i p := by
  let mid : Fin (2 ^ (ℓ' + 1)) → ℝ := fun j ↦
    if hj : j.val < 2 ^ ℓ' then a
    else sepEndpointConfig ℓ' ai_i bi_i ⟨j.val - 2 ^ ℓ', by
      have hpow2 : 2 ^ (ℓ' + 1) = 2 * 2 ^ ℓ' := by ring
      have := j.isLt; omega⟩
  let embU : Fin (2 ^ ℓ') ↪ Fin (2 ^ (ℓ' + 1)) :=
    ⟨fun s ↦ ⟨2 ^ ℓ' + s.val, by
        have hpow2 : 2 ^ (ℓ' + 1) = 2 * 2 ^ ℓ' := by ring
        have := s.isLt; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hmid_emb : (fun s : Fin (2 ^ ℓ') ↦ mid (embU s)) = sepEndpointConfig ℓ' ai_i bi_i := by
    ext s; dsimp only [mid]
    have hemb_val : (embU s).val = 2 ^ ℓ' + s.val := rfl
    have hge : ¬ (embU s).val < 2 ^ ℓ' := by rw [hemb_val]; omega
    rw [dite_eq_right hge]; congr 1; ext; change (embU s).val - 2 ^ ℓ' = s.val; rw [hemb_val]; omega
  rcases validKServerScheduleOn_embed_servers embU (init := mid)
      (fun j ↦ by
        dsimp only [mid]; split_ifs with hj
        · exact ⟨le_rfl, hab⟩
        · have hm := sepEndpointConfig_mem_Icc ℓ' habi ⟨j.val - 2 ^ ℓ', by
            have hpow2 : 2 ^ (ℓ' + 1) = 2 * 2 ^ ℓ' := by ring
            have := j.isLt; omega⟩
          exact ⟨le_trans (le_trans ha_lo hlo_ai) hm.1, le_trans hm.2 hbi_b⟩)
      (fun _ _ ↦ rfl) ⟨by rw [hmid_emb]; exact hq0.1,
        fun r s ↦ ⟨le_trans (le_trans ha_lo hlo_ai) (hq0.2.1 r s).1,
          le_trans (hq0.2.1 r s).2 hbi_b⟩, hq0.2.2⟩ with ⟨q0', hq0', hq0'_cost⟩
  rw [hmid_emb] at hq0'_cost
  rcases validKServerScheduleOn_change_init (sepEndpointConfig_mem_Icc (ℓ' + 1) hab)
      hq0' (fin := mid) with ⟨q0'', hq0'', hq0''_cost⟩
  have hq0''_end := validKServerScheduleOn_change_fin q0'' mid (sepEndpointConfig (ℓ' + 1) a b)
  simp_rw [abs_sub_comm (sepEndpointConfig (ℓ' + 1) a b _)] at hq0''_end
  have hshift_U :
      (∑ j : Fin (2 ^ (ℓ' + 1)), |mid j - sepEndpointConfig (ℓ' + 1) a b j|) ≤
        ((2 ^ ℓ' : ℕ) : ℝ) * (b - c_lo) := by
    have heach : ∀ j : Fin (2 ^ (ℓ' + 1)),
        |mid j - sepEndpointConfig (ℓ' + 1) a b j| ≤
          if j.val < 2 ^ ℓ' then 0 else b - c_lo := fun j ↦ by
      dsimp only [mid, sepEndpointConfig]
      by_cases hj : j.val < 2 ^ ℓ'
      · simp [hj]
      · have hidx : j.val - 2 ^ ℓ' < 2 ^ ℓ' := by
          have hjlt := j.isLt
          have h2 : 2 ^ (ℓ' + 1) = 2 ^ ℓ' + 2 ^ ℓ' := by ring
          omega
        have hm := sepEndpointConfig_mem_Icc ℓ' habi ⟨j.val - 2 ^ ℓ', hidx⟩
        dsimp only [sepEndpointConfig] at hm
        simp only [hj, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (le_trans hm.2 hbi_b))]
        linarith [hm.1, hlo_ai]
    calc ∑ j : Fin (2 ^ (ℓ' + 1)), |mid j - sepEndpointConfig (ℓ' + 1) a b j|
      _ ≤ ∑ j : Fin (2 ^ (ℓ' + 1)), if j.val < 2 ^ ℓ' then 0 else b - c_lo :=
          Finset.sum_le_sum fun j _ ↦ heach j
      _ = ((2 ^ ℓ' : ℕ) : ℝ) * (b - c_lo) := by rw [sum_ite_lt_two_pow]; ring
  have hphi_i := le_phiWeightedBound_self (gSepBound t ℓ') hi
  have h2pow_eq : 2 * ((2 ^ ℓ' : ℕ) : ℝ) = ((2 ^ (ℓ' + 1) : ℕ) : ℝ) := by
    have : 2 * 2 ^ ℓ' = 2 ^ (ℓ' + 1) := by ring
    exact_mod_cast this
  refine ⟨q0'', hq0'', ?_⟩
  have hmul_phi := mul_le_mul_of_nonneg_left hphi_i (sub_nonneg.mpr habi)
  nlinarith

private theorem serve_large_block {t ℓ' p m_i : ℕ}
    {a b ai_i bi_i : ℝ} (hab : a ≤ b) (hai_a : a ≤ ai_i) (habi : ai_i ≤ bi_i) (hbi_b : bi_i ≤ b)
    {Xi : Fin m_i → ℝ} {q0 : Fin (m_i + 1) → Fin (2 ^ (ℓ' + 1)) → ℝ}
    (hq0 : ValidKServerScheduleOn (2 ^ (ℓ' + 1)) m_i ai_i bi_i
      (sepEndpointConfig (ℓ' + 1) ai_i bi_i) Xi q0)
    (hq0_cost : kServerScheduleCostTo (2 ^ (ℓ' + 1)) m_i q0
      (sepEndpointConfig (ℓ' + 1) ai_i bi_i) ≤ (bi_i - ai_i) * fSepBound t (ℓ' + 1) m_i p) :
    ∃ qi : Fin (m_i + 1) → Fin (2 ^ (ℓ' + 1)) → ℝ,
      ValidKServerScheduleOn (2 ^ (ℓ' + 1)) m_i a b (sepEndpointConfig (ℓ' + 1) a b) Xi qi ∧
      kServerScheduleCostTo (2 ^ (ℓ' + 1)) m_i qi (sepEndpointConfig (ℓ' + 1) a b) ≤
        ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * ((ai_i - a) + (b - bi_i)) +
          (bi_i - ai_i) * fSepBound t (ℓ' + 1) m_i p := by
  rcases validKServerScheduleOn_change_init (sepEndpointConfig_mem_Icc (ℓ' + 1) hab)
      ⟨hq0.1, fun r j ↦ ⟨le_trans hai_a (hq0.2.1 r j).1, le_trans (hq0.2.1 r j).2 hbi_b⟩, hq0.2.2⟩
      (fin := sepEndpointConfig (ℓ' + 1) ai_i bi_i) with ⟨q0', hq0', hq0'_cost⟩
  have hq0'_end := validKServerScheduleOn_change_fin q0'
    (sepEndpointConfig (ℓ' + 1) ai_i bi_i) (sepEndpointConfig (ℓ' + 1) a b)
  simp_rw [abs_sub_comm (sepEndpointConfig (ℓ' + 1) a b _)] at hq0'_end
  have hsh : (∑ j : Fin (2 ^ (ℓ' + 1)),
      |sepEndpointConfig (ℓ' + 1) ai_i bi_i j - sepEndpointConfig (ℓ' + 1) a b j|) =
      ((2 ^ ℓ' : ℕ) : ℝ) * ((ai_i - a) + (b - bi_i)) := by
    have heach : ∀ j : Fin (2 ^ (ℓ' + 1)),
        |sepEndpointConfig (ℓ' + 1) ai_i bi_i j - sepEndpointConfig (ℓ' + 1) a b j| =
        if j.val < 2 ^ ℓ' then ai_i - a else b - bi_i := fun j ↦ by
      dsimp only [sepEndpointConfig]; simp only [Nat.add_sub_cancel]
      by_cases hlt : j.val < 2 ^ ℓ'
      · simp [hlt, abs_of_nonneg (sub_nonneg.mpr hai_a)]
      · simp [hlt, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hbi_b)]
    simp_rw [heach, sum_ite_lt_two_pow]; ring
  have h2pow_eq : 2 * ((2 ^ ℓ' : ℕ) : ℝ) = ((2 ^ (ℓ' + 1) : ℕ) : ℝ) := by
    have : 2 * 2 ^ ℓ' = 2 ^ (ℓ' + 1) := by ring
    exact_mod_cast this
  refine ⟨q0', hq0', ?_⟩; nlinarith

private theorem exists_kServerScheduleOn_isKSeparable_of_thresh_step {t ℓ' p : ℕ}
    (ht : 2 ≤ t) (hp : 1 ≤ p)
    (ih_ℓ : ∀ {n : ℕ} {a b : ℝ}, a ≤ b → ∀ {X : Fin n → ℝ},
      (∀ i, X i ∈ Set.Icc a b) → IsKSeparableSeq t X →
      ∃ q : Fin (n + 1) → Fin (2 ^ ℓ') → ℝ,
        ValidKServerScheduleOn (2 ^ ℓ') n a b (sepEndpointConfig ℓ' a b) X q ∧
        kServerScheduleCostTo (2 ^ ℓ') n q (sepEndpointConfig ℓ' a b) ≤
          (b - a) * gSepBound t ℓ' n) :
    ∀ {n : ℕ} {a b : ℝ}, a ≤ b → ∀ {X : Fin n → ℝ},
      (∀ i, X i ∈ Set.Icc a b) → IsKSeparableSeq t X →
      ∃ q : Fin (n + 1) → Fin (2 ^ (ℓ' + 1)) → ℝ,
        ValidKServerScheduleOn (2 ^ (ℓ' + 1)) n a b (sepEndpointConfig (ℓ' + 1) a b) X q ∧
        kServerScheduleCostTo (2 ^ (ℓ' + 1)) n q (sepEndpointConfig (ℓ' + 1) a b) ≤
          (b - a) * fSepBound t (ℓ' + 1) n p := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    intro a b hab X hX01 hXsep
    have hphi_nonneg : ∀ m : ℕ, 0 ≤ phiWeightedBound (gSepBound t ℓ') m p := fun m ↦
      le_trans (gSepBound_nonneg t ℓ' 0)
        (le_trans (le_phiWeightedBound_self _ (Nat.zero_le p))
          (phiWeightedBound_mono_n _ (Nat.zero_le m) hp))
    rcases n with _ | _ | r
    · refine ⟨fun _ ↦ sepEndpointConfig (ℓ' + 1) a b,
        validKServerScheduleOn_zero (sepEndpointConfig_mem_Icc (ℓ' + 1) hab) X, ?_⟩
      simp only [kServerScheduleCostTo_def, kServerScheduleCost_def, sub_self, abs_zero,
        Finset.sum_const_zero, add_zero]
      have hf0 : 0 ≤ fSepBound t (ℓ' + 1) 0 p := by
        dsimp only [fSepBound]; simp only [Nat.add_sub_cancel]; have := hphi_nonneg 0; positivity
      exact mul_nonneg (sub_nonneg.mpr hab) hf0
    · rcases eq_or_lt_of_le hab with rfl | hab_lt
      · refine ⟨fun _ ↦ sepEndpointConfig (ℓ' + 1) a a,
          ⟨rfl, fun _ j ↦ sepEndpointConfig_mem_Icc _ le_rfl j,
            fun i ↦ ⟨0, by
              have := le_antisymm (hX01 i).2 (hX01 i).1
              simp [sepEndpointConfig, this]⟩⟩,
          by simp only [kServerScheduleCostTo_def, kServerScheduleCost_def, sepEndpointConfig,
            sub_self, abs_zero, Finset.sum_const_zero, add_zero, zero_mul, le_refl]⟩
      · let q1 : Fin 2 → Fin (2 ^ (ℓ' + 1)) → ℝ := fun r j ↦
          if r.val = 1 ∧ j.val = 0 then X 0 else sepEndpointConfig (ℓ' + 1) a b j
        refine ⟨q1, ⟨funext fun j ↦ by simp [q1], fun r j ↦ by
            dsimp only [q1]; split_ifs; exacts [hX01 0, sepEndpointConfig_mem_Icc _ hab j],
            fun i ↦ by fin_cases i; exact ⟨0, by simp [q1]⟩⟩, ?_⟩
        have hstep1 : (∑ j : Fin (2 ^ (ℓ' + 1)), |q1 1 j - q1 0 j|) = X 0 - a := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 ^ (ℓ' + 1))))]
          have h0 : |q1 1 0 - q1 0 0| = X 0 - a := by
            simp [q1, sepEndpointConfig, abs_of_nonneg (sub_nonneg.mpr (hX01 0).1)]
          have hrest :
              (∑ j ∈ Finset.univ.erase (0 : Fin (2 ^ (ℓ' + 1))), |q1 1 j - q1 0 j|) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
              simp [q1, hj0]
          rw [h0, hrest, add_zero]
        have hstep2 : (∑ j : Fin (2 ^ (ℓ' + 1)), |sepEndpointConfig (ℓ' + 1) a b j - q1 1 j|) =
            X 0 - a := by simp_rw [abs_sub_comm (sepEndpointConfig (ℓ' + 1) a b _)]; exact hstep1
        have hpow_ge : (2 : ℝ) ≤ ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) := by
          have h2 : (2 : ℝ) ≤ ((2 ^ (ℓ' + 1) : ℕ) : ℝ) := by
            have h2nat : 2 ≤ 2 ^ (ℓ' + 1) := by
              simpa using Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 1 ℓ')
            exact_mod_cast h2nat
          have ht3 : (3 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ t + 1)
          nlinarith
        have hf_ge2 : (2 : ℝ) ≤ fSepBound t (ℓ' + 1) 1 p := by
          dsimp only [fSepBound]; simp only [Nat.add_sub_cancel, Nat.cast_one]
          have : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
          have := hphi_nonneg 1; nlinarith
        have hcost1 : kServerScheduleCostTo (2 ^ (ℓ' + 1)) 1 q1 (sepEndpointConfig (ℓ' + 1) a b) =
            2 * (X 0 - a) := by
          rw [kServerScheduleCostTo_def, kServerScheduleCost_def]
          rw [Fin.sum_univ_one]
          simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.last, Fin.mk_one]
          linarith
        nlinarith [(hX01 0).1, (hX01 0).2, sub_pos.mpr hab_lt]
    · rcases eq_or_lt_of_le hab with rfl | hab_lt
      · refine ⟨fun _ ↦ sepEndpointConfig (ℓ' + 1) a a,
          ⟨rfl, fun _ j ↦ sepEndpointConfig_mem_Icc _ le_rfl j,
            fun i ↦ ⟨0, by
              have := le_antisymm (hX01 i).2 (hX01 i).1
              simp [sepEndpointConfig, this]⟩⟩,
          by simp only [kServerScheduleCostTo_def, kServerScheduleCost_def, sepEndpointConfig,
            sub_self, abs_zero, Finset.sum_const_zero, add_zero, zero_mul, le_refl]⟩
      · have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
        rcases exists_nonTrivial_block_decomp hXsep (by omega : 2 ≤ r + 2) with
          ⟨u, hu2, hut, π, m, hm, hblock_sep, hblock_ord⟩
        have hm_pos : ∀ i : Fin u, 0 < m i := fun i ↦ by
          rcases hblock_sep i with ⟨_, hσi, _⟩; exact hσi.one_le_len
        have hm_lt : ∀ i : Fin u, m i < r + 2 := fun i ↦ by
          have hi_ne : ∃ j : Fin u, j ≠ i := by
            rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hne
            · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
            · exact ⟨⟨0, by omega⟩, hne.symm⟩
          rcases hi_ne with ⟨j, hji⟩
          have hsum2 : m i + m j ≤ ∑ k : Fin u, m k := by
            rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)]
            exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)) _
          have := hm_pos j; omega
        let ai : Fin u → ℝ := fun i ↦
          Finset.univ.inf' ⟨⟨0, hm_pos i⟩, Finset.mem_univ _⟩ (seqBlock X m hm i)
        let bi : Fin u → ℝ := fun i ↦
          Finset.univ.sup' ⟨⟨0, hm_pos i⟩, Finset.mem_univ _⟩ (seqBlock X m hm i)
        let wi : Fin u → ℝ := fun i ↦ (bi i - ai i) / (b - a)
        have hai_bi : ∀ i : Fin u, a ≤ ai i ∧ ai i ≤ bi i ∧ bi i ≤ b := fun i ↦ by
          have h0 : (⟨0, hm_pos i⟩ : Fin (m i)) ∈ Finset.univ := Finset.mem_univ _
          refine ⟨?_, le_trans (Finset.inf'_le _ h0) (Finset.le_sup' _ h0), ?_⟩
          · rcases Finset.exists_mem_eq_inf' ⟨⟨0, hm_pos i⟩, h0⟩ (seqBlock X m hm i) with
              ⟨r₀, _, hr₀⟩
            exact le_trans (hX01 _).1 hr₀.symm.le
          · rcases Finset.exists_mem_eq_sup' ⟨⟨0, hm_pos i⟩, h0⟩ (seqBlock X m hm i) with
              ⟨r₀, _, hr₀⟩
            exact le_trans hr₀.le (hX01 _).2
        have hblock_mem : ∀ (i : Fin u) (s : Fin (m i)),
            seqBlock X m hm i s ∈ Set.Icc (ai i) (bi i) :=
          fun i s ↦ ⟨Finset.inf'_le _ (Finset.mem_univ s), Finset.le_sup' _ (Finset.mem_univ s)⟩
        have hsep_iv : ∀ i j : Fin u, π i < π j → bi i < ai j := fun i j hij ↦ by
          rcases Finset.exists_mem_eq_sup' ⟨⟨0, hm_pos i⟩, Finset.mem_univ _⟩
            (seqBlock X m hm i) with ⟨r₀, _, hr₀⟩
          rcases Finset.exists_mem_eq_inf' ⟨⟨0, hm_pos j⟩, Finset.mem_univ _⟩
            (seqBlock X m hm j) with ⟨s₀, _, hs₀⟩
          calc bi i = seqBlock X m hm i r₀ := hr₀
            _ < seqBlock X m hm j s₀ := hblock_ord i j r₀ s₀ hij
            _ = ai j := hs₀.symm
        have hwi_nonneg : ∀ i : Fin u, 0 ≤ wi i := fun i ↦
          div_nonneg (sub_nonneg.mpr (hai_bi i).2.1) (le_of_lt hba_pos)
        have hwi_sum_le : ∀ S : Finset (Fin u), ∑ i ∈ S, wi i ≤ 1 := fun S ↦ by
          dsimp only [wi]; rw [← Finset.sum_div, div_le_one hba_pos]
          exact disjoint_subintervals_sum_le S π ai bi hab (fun i _ ↦ hai_bi i)
            (fun i _ j _ hij ↦ hsep_iv i j hij)
        let αℓ : ℝ := ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)
        have hαℓ_nonneg : 0 ≤ αℓ := by dsimp only [αℓ]; positivity
        let J : Finset (Fin u) := Finset.univ.filter fun i : Fin u ↦ p < m i
        let I : Finset (Fin u) := Finset.univ.filter fun i : Fin u ↦ m i ≤ p
        have hJI_disj : Disjoint J I := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hJI_union : J ∪ I = Finset.univ := by
          ext i; simp only [J, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro (lt_or_ge p (m i))
        have hu_le : (u : ℝ) * ((2 ^ (ℓ' + 1) : ℕ) : ℝ) ≤ αℓ := by
          dsimp only [αℓ]; rw [mul_comm (u : ℝ)]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : u ≤ t + 1))
            (Nat.cast_nonneg _)
        have hbi_eq : ∀ i : Fin u, bi i - ai i = (b - a) * wi i := fun i ↦ by
          dsimp only [wi]; rw [mul_div_cancel₀ _ (ne_of_gt hba_pos)]
        by_cases hJ1 : J.card = 1
        · rcases Finset.card_eq_one.mp hJ1 with ⟨iStar, hJ_eq⟩
          have hsmall_other : ∀ i : Fin u, i ≠ iStar → m i ≤ p := fun i hne ↦ by
            by_contra hgt; push Not at hgt
            have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
            rw [hJ_eq, Finset.mem_singleton] at hiJ; exact hne hiJ
          have hblock_case1 : ∀ i : Fin u,
              ∃ qi : Fin (m i + 1) → Fin (2 ^ (ℓ' + 1)) → ℝ,
                ValidKServerScheduleOn (2 ^ (ℓ' + 1)) (m i) a b
                  (sepEndpointConfig (ℓ' + 1) a b) (seqBlock X m hm i) qi ∧
                kServerScheduleCostTo (2 ^ (ℓ' + 1)) (m i) qi (sepEndpointConfig (ℓ' + 1) a b) ≤
                  ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * (1 - wi iStar) * (b - a) +
                    if i = iStar then (bi iStar - ai iStar) * fSepBound t (ℓ' + 1) (m iStar) p
                    else (bi i - ai i) * phiWeightedBound (gSepBound t ℓ') (m i) p := by
            intro i
            have hrem_eq : (ai iStar - a) + (b - bi iStar) = (1 - wi iStar) * (b - a) := by
              dsimp only [wi]; rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hba_pos)]; ring
            by_cases hi : i = iStar
            · subst hi
              rcases ih_n (m i) (hm_lt i) (hai_bi i).2.1 (hblock_mem i) (hblock_sep i) with
                ⟨q0, hq0, hq0_cost⟩
              rcases serve_large_block hab (hai_bi i).1 (hai_bi i).2.1 (hai_bi i).2.2
                  hq0 hq0_cost with ⟨qi, hqi, hcost⟩
              refine ⟨qi, hqi, ?_⟩
              simp only [↓reduceIte, hrem_eq, ← mul_assoc] at hcost ⊢; exact hcost
            · simp only [hi, ↓reduceIte]
              rcases ih_ℓ (hai_bi i).2.1 (hblock_mem i) (hblock_sep i) with ⟨q0, hq0, hq0_cost⟩
              rcases lt_trichotomy (π i) (π iStar) with hlt | heq | hgt
              · rcases serve_small_block_lower (hsmall_other i hi) hab (hai_bi i).1 (hai_bi i).2.1
                    (le_of_lt (hsep_iv i iStar hlt))
                    (le_trans (hai_bi iStar).2.1 (hai_bi iStar).2.2)
                    hq0 hq0_cost with ⟨qi, hqi, hcost⟩
                refine ⟨qi, hqi, ?_⟩
                have : ai iStar - a ≤ (1 - wi iStar) * (b - a) := by
                  linarith [hrem_eq, (hai_bi iStar).2.2]
                have : (0 : ℝ) ≤ ((2 ^ (ℓ' + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
                nlinarith
              · exact absurd (π.injective heq) hi
              · rcases serve_small_block_upper (hsmall_other i hi) hab
                    (le_trans (hai_bi iStar).1 (hai_bi iStar).2.1)
                    (le_of_lt (hsep_iv iStar i hgt))
                    (hai_bi i).2.1 (hai_bi i).2.2 hq0 hq0_cost with ⟨qi, hqi, hcost⟩
                refine ⟨qi, hqi, ?_⟩
                have : b - bi iStar ≤ (1 - wi iStar) * (b - a) := by
                  linarith [hrem_eq, (hai_bi iStar).1]
                have : (0 : ℝ) ≤ ((2 ^ (ℓ' + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
                nlinarith
          choose pBlock hpBlock hcostBlock using hblock_case1
          rcases concat_seqBlocks m hm (sepEndpointConfig_mem_Icc (ℓ' + 1) hab)
              pBlock hpBlock _ hcostBlock with ⟨qAll, hqAll, hcostAll⟩
          refine ⟨qAll, hqAll, ?_⟩
          have hwiStar_le1 : wi iStar ≤ 1 := by
            have := hwi_sum_le {iStar}; rwa [Finset.sum_singleton] at this
          have hshift_tot :
              (∑ _i : Fin u, ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * (1 - wi iStar) * (b - a)) ≤
                (b - a) * ((1 - wi iStar) * αℓ) := by
            calc ∑ _i : Fin u, ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * (1 - wi iStar) * (b - a)
              _ = (b - a) * ((1 - wi iStar) * ((u : ℝ) * ((2 ^ (ℓ' + 1) : ℕ) : ℝ))) := by
                  simp [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ (b - a) * ((1 - wi iStar) * αℓ) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le (by linarith))
                    (sub_nonneg.mpr hab)
          have hphi_comb :
              wi iStar * phiWeightedBound (gSepBound t ℓ') (r + 2) p +
                (∑ i ∈ Finset.univ.erase iStar,
                  wi i * phiWeightedBound (gSepBound t ℓ') (m i) p) ≤
                phiWeightedBound (gSepBound t ℓ') (r + 2) p := by
            have hsum_le :
                (∑ i ∈ Finset.univ.erase iStar,
                  wi i * phiWeightedBound (gSepBound t ℓ') (m i) p) ≤
                (∑ i ∈ Finset.univ.erase iStar, wi i) *
                  phiWeightedBound (gSepBound t ℓ') (r + 2) p := by
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hwi_nonneg i)
              exact phiWeightedBound_mono_n (gSepBound t ℓ') (le_of_lt (hm_lt i)) hp
            have hw_tot : wi iStar + ∑ i ∈ Finset.univ.erase iStar, wi i ≤ 1 := by
              rw [Finset.add_sum_erase Finset.univ wi (Finset.mem_univ iStar)]
              exact hwi_sum_le Finset.univ
            have hw_prod := mul_le_mul_of_nonneg_right hw_tot (hphi_nonneg (r + 2))
            linarith
          have hrec_sum :
              (∑ i : Fin u,
                if i = iStar then (bi iStar - ai iStar) * fSepBound t (ℓ' + 1) (m iStar) p
                else (bi i - ai i) * phiWeightedBound (gSepBound t ℓ') (m i) p) ≤
              (b - a) * (wi iStar * αℓ + αℓ * ((r + 2 : ℕ) : ℝ) / (p : ℝ) +
                phiWeightedBound (gSepBound t ℓ') (r + 2) p) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iStar)]
            simp only [↓reduceIte]
            have hrest :
                (∑ i ∈ Finset.univ.erase iStar,
                  if i = iStar then (bi iStar - ai iStar) * fSepBound t (ℓ' + 1) (m iStar) p
                  else (bi i - ai i) * phiWeightedBound (gSepBound t ℓ') (m i) p) =
                (b - a) * ∑ i ∈ Finset.univ.erase iStar,
                  wi i * phiWeightedBound (gSepBound t ℓ') (m i) p := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp only [Finset.ne_of_mem_erase hi, ↓reduceIte, hbi_eq i]; ring
            have hmStar_le : ((m iStar : ℕ) : ℝ) / (p : ℝ) ≤ ((r + 2 : ℕ) : ℝ) / (p : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt (hm_lt iStar))
                (le_of_lt hp_pos)
            have h1 := mul_le_mul hwiStar_le1 (mul_le_mul_of_nonneg_left hmStar_le hαℓ_nonneg)
              (show (0 : ℝ) ≤ αℓ * (((m iStar : ℕ) : ℝ) / (p : ℝ)) by positivity) zero_le_one
            have hmono_star := mul_le_mul_of_nonneg_left
              (phiWeightedBound_mono_n (gSepBound t ℓ') (le_of_lt (hm_lt iStar)) hp)
              (mul_nonneg (le_of_lt hba_pos) (hwi_nonneg iStar))
            have h1_b := mul_le_mul_of_nonneg_left h1 (le_of_lt hba_pos)
            have hphi_b := mul_le_mul_of_nonneg_left hphi_comb (le_of_lt hba_pos)
            rw [hrest, hbi_eq iStar]; dsimp only [fSepBound]; simp only [Nat.add_sub_cancel]
            change (b - a) * wi iStar * (αℓ * (((m iStar : ℕ) : ℝ) / (p : ℝ) + 1) +
                phiWeightedBound (gSepBound t ℓ') (m iStar) p) +
              (b - a) * ∑ i ∈ Finset.univ.erase iStar,
                wi i * phiWeightedBound (gSepBound t ℓ') (m i) p ≤
              (b - a) * (wi iStar * αℓ + αℓ * ((r + 2 : ℕ) : ℝ) / (p : ℝ) +
                phiWeightedBound (gSepBound t ℓ') (r + 2) p)
            have halg_eq :
                (b - a) * wi iStar * (αℓ * (((m iStar : ℕ) : ℝ) / (p : ℝ) + 1) +
                  phiWeightedBound (gSepBound t ℓ') (m iStar) p) +
                (b - a) * ∑ i ∈ Finset.univ.erase iStar,
                  wi i * phiWeightedBound (gSepBound t ℓ') (m i) p =
                (b - a) * (wi iStar * αℓ) +
                (b - a) * (wi iStar * (αℓ * (((m iStar : ℕ) : ℝ) / (p : ℝ)))) +
                ((b - a) * wi iStar * phiWeightedBound (gSepBound t ℓ') (m iStar) p +
                  (b - a) * ∑ i ∈ Finset.univ.erase iStar,
                    wi i * phiWeightedBound (gSepBound t ℓ') (m i) p) := by ring
            have hrhs_eq :
                (b - a) * (wi iStar * αℓ + αℓ * ((r + 2 : ℕ) : ℝ) / (p : ℝ) +
                  phiWeightedBound (gSepBound t ℓ') (r + 2) p) =
                (b - a) * (wi iStar * αℓ) + (b - a) * (1 * (αℓ * (((r + 2 : ℕ) : ℝ) / (p : ℝ)))) +
                (b - a) * (wi iStar * phiWeightedBound (gSepBound t ℓ') (r + 2) p +
                  ∑ i ∈ Finset.univ.erase iStar,
                    wi i * phiWeightedBound (gSepBound t ℓ') (m i) p) +
                ((b - a) * phiWeightedBound (gSepBound t ℓ') (r + 2) p -
                  (b - a) * (wi iStar * phiWeightedBound (gSepBound t ℓ') (r + 2) p +
                    ∑ i ∈ Finset.univ.erase iStar,
                      wi i * phiWeightedBound (gSepBound t ℓ') (m i) p)) := by ring
            linarith
          rw [Finset.sum_add_distrib] at hcostAll
          dsimp only [fSepBound]; simp only [Nat.add_sub_cancel]
          have hfin_eq :
              (b - a) * ((1 - wi iStar) * αℓ) +
              (b - a) * (wi iStar * αℓ + αℓ * ((r + 2 : ℕ) : ℝ) / (p : ℝ) +
                phiWeightedBound (gSepBound t ℓ') (r + 2) p) =
              (b - a) * (αℓ * (((r + 2 : ℕ) : ℝ) / (p : ℝ) + 1) +
                phiWeightedBound (gSepBound t ℓ') (r + 2) p) := by ring
          linarith
        · have hblock_case2 : ∀ i : Fin u,
              ∃ qi : Fin (m i + 1) → Fin (2 ^ (ℓ' + 1)) → ℝ,
                ValidKServerScheduleOn (2 ^ (ℓ' + 1)) (m i) a b
                  (sepEndpointConfig (ℓ' + 1) a b) (seqBlock X m hm i) qi ∧
                kServerScheduleCostTo (2 ^ (ℓ' + 1)) (m i) qi (sepEndpointConfig (ℓ' + 1) a b) ≤
                  ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * (b - a) +
                    if p < m i then (bi i - ai i) * fSepBound t (ℓ' + 1) (m i) p
                    else (bi i - ai i) * phiWeightedBound (gSepBound t ℓ') (m i) p := by
            intro i; by_cases hgt : p < m i
            · simp only [hgt, ↓reduceIte]
              rcases ih_n (m i) (hm_lt i) (hai_bi i).2.1 (hblock_mem i) (hblock_sep i) with
                ⟨q0, hq0, hq0_cost⟩
              rcases serve_large_block hab (hai_bi i).1 (hai_bi i).2.1 (hai_bi i).2.2
                  hq0 hq0_cost with ⟨qi, hqi, hcost⟩
              refine ⟨qi, hqi, ?_⟩
              have hrem_le : (ai i - a) + (b - bi i) ≤ b - a := by linarith [(hai_bi i).2.1]
              have : (0 : ℝ) ≤ ((2 ^ (ℓ' + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
              nlinarith
            · simp only [hgt, ↓reduceIte]
              rcases ih_ℓ (hai_bi i).2.1 (hblock_mem i) (hblock_sep i) with ⟨q0, hq0, hq0_cost⟩
              exact serve_small_block_lower (Nat.not_lt.mp hgt) hab (hai_bi i).1 (hai_bi i).2.1
                (hai_bi i).2.2 le_rfl hq0 hq0_cost
          choose pBlock hpBlock hcostBlock using hblock_case2
          rcases concat_seqBlocks m hm (sepEndpointConfig_mem_Icc (ℓ' + 1) hab)
              pBlock hpBlock _ hcostBlock with ⟨qAll, hqAll, hcostAll⟩
          refine ⟨qAll, hqAll, ?_⟩
          rw [Finset.sum_add_distrib] at hcostAll
          have hshift_tot :
              (∑ _i : Fin u, ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * (b - a)) ≤ (b - a) * αℓ := by
            calc ∑ _i : Fin u, ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * (b - a)
              _ = (b - a) * ((u : ℝ) * ((2 ^ (ℓ' + 1) : ℕ) : ℝ)) := by
                  simp [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ (b - a) * αℓ := mul_le_mul_of_nonneg_left hu_le (sub_nonneg.mpr hab)
          have hphi_all : (∑ i : Fin u, wi i * phiWeightedBound (gSepBound t ℓ') (m i) p) ≤
                phiWeightedBound (gSepBound t ℓ') (r + 2) p :=
            phiWeightedBound_subconvex_sum (gSepBound t ℓ') wi m hwi_nonneg (hwi_sum_le _)
              hm.le hp (gSepBound_nonneg t ℓ' 0)
          have hJ_excess : (∑ i ∈ J, (2 * wi i - 1)) ≤ 0 := by
            rcases Nat.eq_zero_or_pos J.card with hJ0 | hJpos
            · have hJe : J = ∅ := Finset.card_eq_zero.mp hJ0; rw [hJe]; simp
            · have hJ2 : (2 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ J.card)
              have hWJ : ∑ i ∈ J, wi i ≤ 1 := hwi_sum_le J
              simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
                nsmul_eq_mul, mul_one]; linarith
          have hJ_term : ∀ i ∈ J,
              (bi i - ai i) * fSepBound t (ℓ' + 1) (m i) p ≤
              (b - a) * (αℓ * (((m i : ℕ) : ℝ) / (p : ℝ)) + (2 * wi i - 1) * αℓ +
                wi i * phiWeightedBound (gSepBound t ℓ') (m i) p) := by
            intro i hiJ
            have hmi_gt : p < m i := (Finset.mem_filter.mp hiJ).2
            have hmi_ge1 : (1 : ℝ) ≤ ((m i : ℕ) : ℝ) / (p : ℝ) := by
              rw [one_le_div hp_pos]; exact_mod_cast le_of_lt hmi_gt
            have hwi_le1 : wi i ≤ 1 := by
              have := hwi_sum_le {i}; simp only [Finset.sum_singleton] at this; exact this
            have hquad : wi i * (((m i : ℕ) : ℝ) / (p : ℝ)) + wi i ≤
                ((m i : ℕ) : ℝ) / (p : ℝ) + (2 * wi i - 1) := by nlinarith
            rw [hbi_eq i]; dsimp only [fSepBound]; simp only [Nat.add_sub_cancel]
            change (b - a) * wi i * (αℓ * (((m i : ℕ) : ℝ) / (p : ℝ) + 1) +
                phiWeightedBound (gSepBound t ℓ') (m i) p) ≤ _
            have hmul_α := mul_le_mul_of_nonneg_left hquad hαℓ_nonneg
            have hinner : wi i * (αℓ * (((m i : ℕ) : ℝ) / (p : ℝ) + 1) +
                  phiWeightedBound (gSepBound t ℓ') (m i) p) ≤
                αℓ * (((m i : ℕ) : ℝ) / (p : ℝ)) + (2 * wi i - 1) * αℓ +
                  wi i * phiWeightedBound (gSepBound t ℓ') (m i) p := by linarith
            exact le_trans (by rw [mul_assoc])
              (mul_le_mul_of_nonneg_left hinner (le_of_lt hba_pos))
          have hrec_sum :
              (∑ i : Fin u,
                if p < m i then (bi i - ai i) * fSepBound t (ℓ' + 1) (m i) p
                else (bi i - ai i) * phiWeightedBound (gSepBound t ℓ') (m i) p) ≤
              (b - a) * (αℓ * (((r + 2 : ℕ) : ℝ) / (p : ℝ)) +
                phiWeightedBound (gSepBound t ℓ') (r + 2) p) := by
            rw [← hJI_union, Finset.sum_union hJI_disj]
            have hJ_sum :
                (∑ i ∈ J, if p < m i then (bi i - ai i) * fSepBound t (ℓ' + 1) (m i) p
                  else (bi i - ai i) * phiWeightedBound (gSepBound t ℓ') (m i) p) ≤
                (b - a) * (αℓ * (((r + 2 : ℕ) : ℝ) / (p : ℝ)) +
                  ∑ i ∈ J, wi i * phiWeightedBound (gSepBound t ℓ') (m i) p) := by
              have h1 : (∑ i ∈ J, if p < m i then (bi i - ai i) * fSepBound t (ℓ' + 1) (m i) p
                  else (bi i - ai i) * phiWeightedBound (gSepBound t ℓ') (m i) p) ≤
                ∑ i ∈ J, (b - a) * (αℓ * (((m i : ℕ) : ℝ) / (p : ℝ)) + (2 * wi i - 1) * αℓ +
                  wi i * phiWeightedBound (gSepBound t ℓ') (m i) p) :=
                Finset.sum_le_sum fun i hiJ ↦ by
                  have hp_i : p < m i := (Finset.mem_filter.mp hiJ).2
                  simp only [hp_i, ↓reduceIte]; exact hJ_term i hiJ
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
                ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div] at h1
              have hmJ_nat : ∑ i ∈ J, m i ≤ r + 2 :=
                le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ J)) hm.le
              have hmJ_le : ((∑ i ∈ J, m i : ℕ) : ℝ) / (p : ℝ) ≤ ((r + 2 : ℕ) : ℝ) / (p : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hmJ_nat) (le_of_lt hp_pos)
              have h1' := mul_le_mul_of_nonneg_left hmJ_le hαℓ_nonneg
              have h2' := mul_le_mul_of_nonneg_right hJ_excess hαℓ_nonneg
              have h3' : (∑ i ∈ J, ((m i : ℕ) : ℝ)) = ((∑ i ∈ J, m i : ℕ) : ℝ) :=
                (Nat.cast_sum J m).symm
              rw [h3'] at h1
              exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hba_pos))
            have hI_sum :
                (∑ i ∈ I, if p < m i then (bi i - ai i) * fSepBound t (ℓ' + 1) (m i) p
                  else (bi i - ai i) * phiWeightedBound (gSepBound t ℓ') (m i) p) =
                (b - a) * ∑ i ∈ I, wi i * phiWeightedBound (gSepBound t ℓ') (m i) p := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hiI ↦ ?_
              have hp_i : ¬ p < m i := Nat.not_lt.mpr (Finset.mem_filter.mp hiI).2
              simp only [hp_i, ↓reduceIte, hbi_eq i]; ring
            rw [hI_sum]
            exact le_trans (add_le_add_left hJ_sum _)
              (by rw [← mul_add, add_assoc, ← Finset.sum_union hJI_disj, hJI_union]
                  exact mul_le_mul_of_nonneg_left
                    (add_le_add_right hphi_all _) (le_of_lt hba_pos))
          have hfin_eq :
              (b - a) * αℓ + (b - a) * (αℓ * (((r + 2 : ℕ) : ℝ) / (p : ℝ)) +
                phiWeightedBound (gSepBound t ℓ') (r + 2) p) =
              (b - a) * fSepBound t (ℓ' + 1) (r + 1 + 1) p := by
            rw [show r + 1 + 1 = r + 2 by omega]; dsimp only [fSepBound]
            simp only [Nat.add_sub_cancel]; ring
          linarith

/-- **Lemma `p:k-server-sep-ub-ind2`**: for `2 ≤ t`, `ℓ n : ℕ`, `a ≤ b`, and any `t`-separable
sequence `X : Fin n → ℝ` in `[a, b]^n`, there exists a `(2 ^ ℓ)`-server schedule from
`sepEndpointConfig ℓ a b` to `sepEndpointConfig ℓ a b` of cost at most `(b - a) * g_ℓ(n)`. -/
theorem exists_kServerScheduleOn_isKSeparable {t ℓ n : ℕ} (ht : 2 ≤ t) {a b : ℝ} (hab : a ≤ b)
    {X : Fin n → ℝ} (hX01 : ∀ i : Fin n, X i ∈ Set.Icc a b) (hXsep : IsKSeparableSeq t X) :
    ∃ q : Fin (n + 1) → Fin (2 ^ ℓ) → ℝ,
      ValidKServerScheduleOn (2 ^ ℓ) n a b (sepEndpointConfig ℓ a b) X q ∧
      kServerScheduleCostTo (2 ^ ℓ) n q (sepEndpointConfig ℓ a b) ≤
        (b - a) * gSepBound t ℓ n := by
  induction ℓ generalizing n a b with
  | zero =>
    rcases validKServerScheduleOn_one_server (n := n) (a := a) (b := b)
        (init := sepEndpointConfig 0 a b) (fin := sepEndpointConfig 0 a b)
        (sepEndpointConfig_mem_Icc 0 hab 0) (sepEndpointConfig_mem_Icc 0 hab 0) hX01 with
      ⟨q, hq, hcost⟩
    refine ⟨q, hq, ?_⟩
    have hg0 : ((n : ℝ) + 1) * (b - a) ≤ (b - a) * gSepBound t 0 n := by
      dsimp only [gSepBound]
      simp only [zero_add, Nat.cast_one, div_one, Real.rpow_one, pow_zero]
      have h2_2 : ((2 ^ 2 : ℕ) : ℝ) = 4 := by norm_num
      rw [h2_2]
      have ht3 : (3 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ t + 1)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have hlin :
          (n : ℝ) + 1 ≤ 4 * ((t + 1 : ℕ) : ℝ) * (n : ℝ) + 3 * 1 * ((t + 1 : ℕ) : ℝ) := by
        nlinarith
      calc ((n : ℝ) + 1) * (b - a) = (b - a) * ((n : ℝ) + 1) := mul_comm _ _
        _ ≤ (b - a) * (4 * ((t + 1 : ℕ) : ℝ) * (n : ℝ) + 3 * 1 * ((t + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlin hba
    exact le_trans hcost hg0
  | succ ℓ' ih =>
    rcases n with _ | r
    · refine ⟨fun _ ↦ sepEndpointConfig (ℓ' + 1) a b,
        validKServerScheduleOn_zero (sepEndpointConfig_mem_Icc (ℓ' + 1) hab) X, ?_⟩
      simp only [kServerScheduleCostTo_def, kServerScheduleCost_def, sub_self, abs_zero,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (sub_nonneg.mpr hab) (gSepBound_nonneg t (ℓ' + 1) 0)
    · obtain ⟨hp1, hp_rpow_le, hN_div_p⟩ := floor_rpow_ratio_bounds ℓ' r
      set N : ℝ := ((r + 1 : ℕ) : ℝ)
      set p : ℕ := ⌊N ^ (((ℓ' + 1 : ℕ) : ℝ) / ((ℓ' + 2 : ℕ) : ℝ))⌋₊
      rcases exists_kServerScheduleOn_isKSeparable_of_thresh_step ht hp1 ih hab hX01 hXsep with
        ⟨q, hq, hcost⟩
      refine ⟨q, hq, ?_⟩
      have hl1_pos : (0 : ℝ) < ((ℓ' + 1 : ℕ) : ℝ) := by positivity
      have hphi_le : phiWeightedBound (gSepBound t ℓ') (r + 1) p ≤
          ((2 ^ (ℓ' + 2) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) *
            (p : ℝ) ^ ((1 : ℝ) / ((ℓ' + 1 : ℕ) : ℝ)) +
            3 * ((2 ^ ℓ' : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) :=
        phiWeightedBound_le_rpow (Or.inr hp1) (by positivity)
          (by rw [div_le_one hl1_pos]; exact_mod_cast Nat.le_add_left 1 ℓ')
          (by positivity) (fun _ _ ↦ le_rfl)
      have hf_le_g : fSepBound t (ℓ' + 1) (r + 1) p ≤ gSepBound t (ℓ' + 1) (r + 1) := by
        dsimp only [fSepBound, gSepBound]; simp only [Nat.add_sub_cancel]
        have hpow_eq : 2 * ((2 ^ (ℓ' + 1) : ℕ) : ℝ) = ((2 ^ (ℓ' + 2) : ℕ) : ℝ) := by
          have hnat : 2 * 2 ^ (ℓ' + 1) = 2 ^ (ℓ' + 2) := by ring
          exact_mod_cast hnat
        have hpow_eq3 : 2 * ((2 ^ (ℓ' + 2) : ℕ) : ℝ) = ((2 ^ (ℓ' + 3) : ℕ) : ℝ) := by
          have hnat : 2 * 2 ^ (ℓ' + 2) = 2 ^ (ℓ' + 3) := by ring
          exact_mod_cast hnat
        have hpow_eq0 : 2 * ((2 ^ ℓ' : ℕ) : ℝ) = ((2 ^ (ℓ' + 1) : ℕ) : ℝ) := by
          have hnat : 2 * 2 ^ ℓ' = 2 ^ (ℓ' + 1) := by ring
          exact_mod_cast hnat
        have ht_nonneg : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have h1 := mul_le_mul_of_nonneg_left hp_rpow_le
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ (ℓ' + 2))) ht_nonneg)
        have h2 := mul_le_mul_of_nonneg_left hN_div_p
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ (ℓ' + 1))) ht_nonneg)
        have h2_rew : ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) * (N / (p : ℝ)) ≤
            ((2 ^ (ℓ' + 2) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) *
              N ^ ((1 : ℝ) / ((ℓ' + 2 : ℕ) : ℝ)) := by rw [← hpow_eq]; linarith
        have hconst : ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) +
            3 * ((2 ^ ℓ' : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) ≤
            3 * ((2 ^ (ℓ' + 1) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) := by
          rw [← hpow_eq0]; nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ ℓ')]
        rw [← hpow_eq3] at *; nlinarith
      exact le_trans hcost (mul_le_mul_of_nonneg_left hf_le_g (sub_nonneg.mpr hab))

/-- **Lemma `p:k-server-sep-ub-ind1`**: for `2 ≤ t`, `1 ≤ ℓ`, `1 ≤ p`, `a ≤ b`, and any
`t`-separable sequence `X : Fin n → ℝ` in `[a, b]^n`, there exists a `(2 ^ ℓ)`-server schedule
of cost at most `(b - a) * f_ℓ(n, p)`. -/
theorem exists_kServerScheduleOn_isKSeparable_of_thresh {t ℓ n p : ℕ} (ht : 2 ≤ t) (hℓ : 1 ≤ ℓ)
    (hp : 1 ≤ p) {a b : ℝ} (hab : a ≤ b) {X : Fin n → ℝ}
    (hX01 : ∀ i : Fin n, X i ∈ Set.Icc a b) (hXsep : IsKSeparableSeq t X) :
    ∃ q : Fin (n + 1) → Fin (2 ^ ℓ) → ℝ,
      ValidKServerScheduleOn (2 ^ ℓ) n a b (sepEndpointConfig ℓ a b) X q ∧
      kServerScheduleCostTo (2 ^ ℓ) n q (sepEndpointConfig ℓ a b) ≤
        (b - a) * fSepBound t ℓ n p := by
  rcases ℓ with _ | ℓ'
  · omega
  · exact exists_kServerScheduleOn_isKSeparable_of_thresh_step ht hp
      (exists_kServerScheduleOn_isKSeparable ht) hab hX01 hXsep

/-- **Theorem `p:k-server-sep-ub`** (`t`-separable upper bound): for `2 ≤ t`, `1 ≤ k`, and any
`t`-separable request sequence `X : Fin n → ℝ` in `[0, 1]^n`,
`OPT_k(X) ≤ 4 k (t + 1) (n^{1 / (⌊log_2 k⌋ + 1)} + 1)`. -/
theorem kServerOpt_le_of_isKSeparable {t k n : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX01 : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) (hXsep : IsKSeparableSeq t X) :
    kServerOpt k n X ≤
      4 * (k : ℝ) * ((t + 1 : ℕ) : ℝ) *
        ((n : ℝ) ^ ((1 : ℝ) / ((Nat.log 2 k + 1 : ℕ) : ℝ)) + 1) := by
  let ℓ := Nat.log 2 k
  have h2pow_le : 2 ^ ℓ ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h2pow_pos : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  rcases exists_kServerScheduleOn_isKSeparable ht (ℓ := ℓ) zero_le_one hX01 hXsep with
    ⟨q, hq, hq_cost⟩
  rcases validKServerScheduleOn_change_init (init := fun _ ↦ 0)
      (fun _ ↦ ⟨le_rfl, zero_le_one⟩) hq (fin := sepEndpointConfig ℓ 0 1) with ⟨p, hp, hp_cost⟩
  have hshift :
      (∑ j : Fin (2 ^ ℓ), |sepEndpointConfig ℓ 0 1 j - 0|) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
    calc ∑ j : Fin (2 ^ ℓ), |sepEndpointConfig ℓ 0 1 j - 0|
      _ ≤ ∑ _j : Fin (2 ^ ℓ), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          dsimp only [sepEndpointConfig]; split_ifs <;> simp
      _ = ((2 ^ ℓ : ℕ) : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hopt_pow := kServerOpt_le_of_on_unit (sepEndpointConfig ℓ 0 1) hp
  have hopt_le := le_trans (kServerOpt_le_of_le_servers h2pow_pos h2pow_le hX01) hopt_pow
  have h4pow : ((2 ^ (ℓ + 2) : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by
    have hnat : 2 ^ (ℓ + 2) ≤ 4 * k := by
      have : 2 ^ (ℓ + 2) = 4 * 2 ^ ℓ := by ring
      omega
    exact_mod_cast hnat
  have h4pow0 : 4 * ((2 ^ ℓ : ℕ) : ℝ) = ((2 ^ (ℓ + 2) : ℕ) : ℝ) := by
    have hnat : 4 * 2 ^ ℓ = 2 ^ (ℓ + 2) := by ring
    exact_mod_cast hnat
  have ht_pos : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + 1)
  have h2l_nn : (0 : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hshift_t : ((2 ^ ℓ : ℕ) : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) :=
    le_mul_of_one_le_right h2l_nn ht_pos
  have hnrpow : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  dsimp only [gSepBound] at hq_cost
  have hmain : ((2 ^ (ℓ + 2) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) *
      (n : ℝ) ^ ((1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ)) ≤
      4 * (k : ℝ) * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4pow (by positivity)) hnrpow
  have htail : 3 * ((2 ^ ℓ : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) + ((2 ^ ℓ : ℕ) : ℝ) ≤
      4 * (k : ℝ) * ((t + 1 : ℕ) : ℝ) := by
    nlinarith
  have hfac : 4 * (k : ℝ) * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ)) +
      4 * (k : ℝ) * ((t + 1 : ℕ) : ℝ) =
      4 * (k : ℝ) * ((t + 1 : ℕ) : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ)) + 1) := by
    ring
  change kServerOpt k n X ≤ 4 * (k : ℝ) * ((t + 1 : ℕ) : ℝ) *
    ((n : ℝ) ^ ((1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ)) + 1)
  linarith

end Papers.arxiv_2310_04236
