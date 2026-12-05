module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.PeelOffTkl

import Mathlib.Tactic

/-!
# Single-Site Parity Symmetry and Pair Correlations for `T_k, S_k`

This module formalizes Appendix A.2 (`\label{lem: symmetry constant T1S1}`, lines 2293–2486)
and the decoupled pair correlations `nu0_basisLastSpinFactor_{tk,sk}_mul` from Section 4.2
of Sheng–Wu (`arXiv:2312.15774v1`).
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. Symmetry and `nu0Fixed` Evaluations (`\label{lem: symmetry constant T1S1}`) -/

lemma nu0Fixed_eq_zero_of_neg_comp' {S m : ℕ} (β D h : ℝ) (e : Fin m ≃ Fin m)
    (F : (Fin m → Spin S) → ℝ) (hF : ∀ s, F (s ∘ e) = -F s) :
    nu0Fixed (S := S) β D h F = 0 := by
  have h1 := nu0Single_comp_equiv (S := S) β D h (fixedPointP S β D h) (fixedPointQ S β D h) e F
  rw [show (fun s ↦ F (s ∘ e)) = fun s ↦ -F s from funext hF, nu0Single_neg] at h1
  change -nu0Fixed (S := S) β D h F = nu0Fixed (S := S) β D h F at h1; linarith

lemma nu0Fixed_swap_neg' {S m : ℕ} (β D h : ℝ) (e : Fin m ≃ Fin m)
    (G H₁ H₂ : (Fin m → Spin S) → ℝ) (hG : ∀ s, G (s ∘ e) = -G s)
    (hH : ∀ s, H₁ (s ∘ e) = H₂ s) :
    nu0Fixed (S := S) β D h (fun s ↦ G s * H₁ s) =
      -nu0Fixed (S := S) β D h (fun s ↦ G s * H₂ s) := by
  have hsw := nu0Single_comp_equiv (S := S) β D h (fixedPointP S β D h) (fixedPointQ S β D h)
    e (fun s ↦ G s * H₁ s)
  rw [show (fun s ↦ G (s ∘ e) * H₁ (s ∘ e)) = fun s ↦ -(G s * H₂ s) from
    funext fun s ↦ by rw [hG, hH]; ring, nu0Single_neg] at hsw
  exact hsw.symm

lemma nu0Fixed_reindex_eq' {S k m : ℕ} (β D h : ℝ) (emb : Fin k ↪ Fin m)
    (F : (Fin k → Spin S) → ℝ) (G : (Fin m → Spin S) → ℝ) (hFG : ∀ s, F (s ∘ emb) = G s) :
    nu0Fixed (S := S) β D h G = nu0Fixed (S := S) β D h F := by
  have hr := nu0Single_reindex (S := S) β D h (fixedPointP S β D h) (fixedPointQ S β D h) emb F
  rw [show (fun s ↦ F (s ∘ emb)) = G from funext hFG, ← nu0Fixed_def] at hr; exact hr

lemma nu0Fixed_antisymm_swap {S m : ℕ} (β D h : ℝ) {v₁ v₂ : Fin m}
    (G : (Fin m → Spin S) → ℝ) (hG : ∀ s, G (s ∘ Equiv.swap v₁ v₂) = -G s) :
    (∀ a b : Fin m, ({a, b} ∩ ({v₁, v₂} : Finset (Fin m))).card ≠ 1 →
      nu0Fixed (S := S) β D h (fun s ↦ G s * (Spin.toReal (s a) * Spin.toReal (s b))) = 0) ∧
    (∀ k : Fin m, k ≠ v₁ → k ≠ v₂ →
      nu0Fixed (S := S) β D h (fun s ↦ G s * (Spin.toReal (s v₁) * Spin.toReal (s k))) =
        -nu0Fixed (S := S) β D h (fun s ↦ G s * (Spin.toReal (s v₂) * Spin.toReal (s k)))) := by
  refine ⟨fun a b hc ↦ nu0Fixed_eq_zero_of_neg_comp' β D h (Equiv.swap v₁ v₂) _ fun s ↦ ?_,
    fun k hk1 hk2 ↦ nu0Fixed_swap_neg' β D h (Equiv.swap v₁ v₂) G _ _ hG fun s ↦ by
      simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2]⟩
  have h1 : ∀ {x y : Fin m}, x ∈ ({v₁, v₂} : Finset (Fin m)) →
      y ∉ ({v₁, v₂} : Finset (Fin m)) → ({x, y} ∩ ({v₁, v₂} : Finset (Fin m))).card = 1 :=
    fun hx hy ↦ by
      rw [show {_, _} ∩ ({v₁, v₂} : Finset (Fin m)) = {_} from by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro ⟨rfl | rfl, hzv⟩; exacts [rfl, absurd (by simpa using hzv) hy],
          by rintro rfl; exact ⟨Or.inl rfl, by simpa using hx⟩⟩, Finset.card_singleton]
  have hsw : Spin.toReal (s (Equiv.swap v₁ v₂ a)) * Spin.toReal (s (Equiv.swap v₁ v₂ b)) =
      Spin.toReal (s a) * Spin.toReal (s b) := by
    by_cases ha : a ∈ ({v₁, v₂} : Finset (Fin m)) <;>
      by_cases hb : b ∈ ({v₁, v₂} : Finset (Fin m))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      by_cases hab : a = b
      · subst b; exfalso; apply hc
        rw [show {a, a} ∩ ({v₁, v₂} : Finset (Fin m)) = {a} from by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, or_self]
          exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, hz ▸ ha⟩⟩, Finset.card_singleton]
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [mul_comm]
    · exact absurd (h1 ha hb) hc
    · rw [Finset.pair_comm] at hc; exact absurd (h1 hb ha) hc
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
      simp [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
  change G (s ∘ Equiv.swap v₁ v₂) *
    (Spin.toReal (s (Equiv.swap v₁ v₂ a)) * Spin.toReal (s (Equiv.swap v₁ v₂ b))) = _
  rw [hG s, hsw]; ring

/-- Internal helper `tkSpinF` shared across `PeelOffTkSk` modules. -/
noncomputable def tkSpinF {S m : ℕ} (v₁ v₂ v₃ : Fin m) (s : Fin m → Spin S) : ℝ :=
  Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)

lemma tkSpinF_def {S m : ℕ} (v₁ v₂ v₃ : Fin m) (s : Fin m → Spin S) :
    tkSpinF v₁ v₂ v₃ s =
      Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃) := by rfl

/-- Internal helper `skSpinF` shared across `PeelOffTkSk` modules. -/
noncomputable def skSpinF {S m : ℕ} (v₁ v₂ : Fin m) (s : Fin m → Spin S) : ℝ :=
  (Spin.toReal (s v₁)) ^ 2 - (Spin.toReal (s v₂)) ^ 2

lemma skSpinF_def {S m : ℕ} (v₁ v₂ : Fin m) (s : Fin m → Spin S) :
    skSpinF v₁ v₂ s = (Spin.toReal (s v₁)) ^ 2 - (Spin.toReal (s v₂)) ^ 2 := by rfl

/-- Symmetry and vanishing under $\nu_0$ (`\label{lem: symmetry constant T1S1}`) for the `T_k`
last-spin factor $\epsilon_{v_1, v_3} - \epsilon_{v_2, v_3}$. -/
theorem lem_symmetry_constant_T1S1_tk {S m : ℕ} (β D h : ℝ) {v₁ v₂ v₃ : Fin m}
    (_h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) :
    (∀ a b : Fin m, ({a, b} ∩ ({v₁, v₂} : Finset (Fin m))).card ≠ 1 →
      nu0Fixed (S := S) β D h (fun s ↦
        (Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)) *
          (Spin.toReal (s a) * Spin.toReal (s b))) = 0) ∧
    (∀ k : Fin m, k ≠ v₁ → k ≠ v₂ →
      nu0Fixed (S := S) β D h (fun s ↦
        (Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)) *
          (Spin.toReal (s v₁) * Spin.toReal (s k))) =
        -nu0Fixed (S := S) β D h (fun s ↦
          (Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)) *
            (Spin.toReal (s v₂) * Spin.toReal (s k)))) :=
  nu0Fixed_antisymm_swap β D h _ fun s ↦ by
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h₁₃.symm h₂₃.symm]; ring

/-- Symmetry and vanishing under $\nu_0$ (`\label{lem: symmetry constant T1S1}`) for the `S_k`
last-spin factor $\epsilon_{v_1}^2 - \epsilon_{v_2}^2$. -/
theorem lem_symmetry_constant_T1S1_sk {S m : ℕ} (β D h : ℝ) {v₁ v₂ : Fin m} (_h₁₂ : v₁ ≠ v₂) :
    (∀ a b : Fin m, ({a, b} ∩ ({v₁, v₂} : Finset (Fin m))).card ≠ 1 →
      nu0Fixed (S := S) β D h (fun s ↦
        ((Spin.toReal (s v₁)) ^ 2 - (Spin.toReal (s v₂)) ^ 2) *
          (Spin.toReal (s a) * Spin.toReal (s b))) = 0) ∧
    (∀ k : Fin m, k ≠ v₁ → k ≠ v₂ →
      nu0Fixed (S := S) β D h (fun s ↦
        ((Spin.toReal (s v₁)) ^ 2 - (Spin.toReal (s v₂)) ^ 2) *
          (Spin.toReal (s v₁) * Spin.toReal (s k))) =
        -nu0Fixed (S := S) β D h (fun s ↦
          ((Spin.toReal (s v₁)) ^ 2 - (Spin.toReal (s v₂)) ^ 2) *
            (Spin.toReal (s v₂) * Spin.toReal (s k)))) :=
  nu0Fixed_antisymm_swap β D h _ fun s ↦ by
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

private def emb2' {m : ℕ} {a b : Fin m} (hab : a ≠ b) : Fin 2 ↪ Fin m :=
  ⟨![a, b], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩

private def emb3' {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin m :=
  ⟨![a, b, c], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩

private def emb4' {m : ℕ} {a b c d : Fin m} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Fin 4 ↪ Fin m :=
  ⟨![a, b, c, d], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩

/-- Explicit $\nu_0$ point evaluations of the `T_k` last-spin factor on `(v₁, v₁)`, `(v₂, v₂)`,
`(v₁, v₃)`, `(v₂, v₃)`, `(v₁, x)`, and `(v₂, x)` for `x ∉ {v₁, v₂, v₃}`. -/
theorem nu0Fixed_tk_eval {S m : ℕ} (β D h : ℝ) {v₁ v₂ v₃ : Fin m}
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) :
    nu0Fixed (S := S) β D h (fun s ↦
        (Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)) *
          (Spin.toReal (s v₁) * Spin.toReal (s v₁))) = constH S β D h ∧
    nu0Fixed (S := S) β D h (fun s ↦
        (Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)) *
          (Spin.toReal (s v₂) * Spin.toReal (s v₂))) = -constH S β D h ∧
    nu0Fixed (S := S) β D h (fun s ↦
        (Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)) *
          (Spin.toReal (s v₁) * Spin.toReal (s v₃))) = constF S β D h ∧
    nu0Fixed (S := S) β D h (fun s ↦
        (Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)) *
          (Spin.toReal (s v₂) * Spin.toReal (s v₃))) = -constF S β D h ∧
    (∀ x : Fin m, x ≠ v₁ → x ≠ v₂ → x ≠ v₃ →
      nu0Fixed (S := S) β D h (fun s ↦
          (Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)) *
            (Spin.toReal (s v₁) * Spin.toReal (s x))) = constG S β D h ∧
      nu0Fixed (S := S) β D h (fun s ↦
          (Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)) *
            (Spin.toReal (s v₂) * Spin.toReal (s x))) = -constG S β D h) := by
  let e3 := emb3' h₁₂ h₁₃ h₂₃
  have h11 : nu0Fixed (S := S) β D h
      (fun s ↦ tkSpinF v₁ v₂ v₃ s * (Spin.toReal (s v₁) * Spin.toReal (s v₁))) = constH S β D h :=
    (nu0Fixed_reindex_eq' β D h e3 (fun s ↦ tkSpinF 0 1 2 s * (Spin.toReal (s 0)) ^ 2) _
      fun s ↦ by simp [tkSpinF, e3, sq]; rfl).trans (constH_def S β D h).symm
  have h22 : nu0Fixed (S := S) β D h
      (fun s ↦ tkSpinF v₁ v₂ v₃ s * (Spin.toReal (s v₂) * Spin.toReal (s v₂))) =
      -constH S β D h :=
    (nu0Fixed_swap_neg' β D h (Equiv.swap v₁ v₂) (tkSpinF v₁ v₂ v₃)
      (fun s ↦ Spin.toReal (s v₂) * Spin.toReal (s v₂))
      (fun s ↦ Spin.toReal (s v₁) * Spin.toReal (s v₁))
      (fun s ↦ by simp [tkSpinF, Equiv.swap_apply_of_ne_of_ne h₁₃.symm h₂₃.symm])
      fun s ↦ by simp).trans (by rw [h11])
  have h13 : nu0Fixed (S := S) β D h
      (fun s ↦ tkSpinF v₁ v₂ v₃ s * (Spin.toReal (s v₁) * Spin.toReal (s v₃))) = constF S β D h :=
    (nu0Fixed_reindex_eq' β D h e3 (fun s ↦ tkSpinF 0 1 2 s * (Spin.toReal (s 0) *
      Spin.toReal (s 2))) _ fun _ ↦ rfl).trans (constF_def S β D h).symm
  dsimp only [tkSpinF] at h11 h22 h13
  have hsym := (lem_symmetry_constant_T1S1_tk (S := S) β D h h₁₂ h₁₃ h₂₃).2
  refine ⟨h11, h22, h13, by linarith [hsym v₃ h₁₃.symm h₂₃.symm, h13], fun z hz1 hz2 hz3 ↦ ?_⟩
  have h1z : nu0Fixed (S := S) β D h
      (fun s ↦ tkSpinF v₁ v₂ v₃ s * (Spin.toReal (s v₁) * Spin.toReal (s z))) = constG S β D h :=
    (nu0Fixed_reindex_eq' β D h (emb4' h₁₂ h₁₃ hz1.symm h₂₃ hz2.symm hz3.symm)
      (fun s ↦ tkSpinF 0 1 2 s * (Spin.toReal (s 0) * Spin.toReal (s 3)))
      _ fun _ ↦ rfl).trans (constG_def S β D h).symm
  dsimp only [tkSpinF] at h1z
  exact ⟨h1z, by linarith [hsym z hz1 hz2, h1z]⟩

/-- Closed-form $\nu_0$ evaluation of the `T_k` last-spin factor against $\epsilon_{x, y}$ for
all replica pairs `(x, y)`. -/
theorem nu0Fixed_tk_mul_spinProd {S m : ℕ} (β D h : ℝ) {v₁ v₂ v₃ : Fin m}
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) (x y : Fin m) :
    nu0Fixed (S := S) β D h (fun s ↦
      (Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)) *
        (Spin.toReal (s x) * Spin.toReal (s y))) =
      (if x = v₁ ∧ y = v₁ then constH S β D h else 0) -
      (if x = v₂ ∧ y = v₂ then constH S β D h else 0) +
      (if (x = v₁ ∧ y = v₃) ∨ (x = v₃ ∧ y = v₁) then constF S β D h else 0) -
      (if (x = v₂ ∧ y = v₃) ∨ (x = v₃ ∧ y = v₂) then constF S β D h else 0) +
      (if (x = v₁ ∧ y ≠ v₁ ∧ y ≠ v₂ ∧ y ≠ v₃) ∨ (y = v₁ ∧ x ≠ v₁ ∧ x ≠ v₂ ∧ x ≠ v₃)
        then constG S β D h else 0) -
      (if (x = v₂ ∧ y ≠ v₁ ∧ y ≠ v₂ ∧ y ≠ v₃) ∨ (y = v₂ ∧ x ≠ v₁ ∧ x ≠ v₂ ∧ x ≠ v₃)
        then constG S β D h else 0) := by
  rcases nu0Fixed_tk_eval (S := S) β D h h₁₂ h₁₃ h₂₃ with ⟨h11, h22, h13, h23, hgx⟩
  have hsym := (lem_symmetry_constant_T1S1_tk (S := S) β D h h₁₂ h₁₃ h₂₃).1
  have h12z := hsym v₁ v₂ (by rw [Finset.inter_self, Finset.card_pair h₁₂]; decide)
  have hcomm : ∀ a b, nu0Fixed (S := S) β D h (fun s ↦ tkSpinF v₁ v₂ v₃ s *
      (Spin.toReal (s a) * Spin.toReal (s b))) = nu0Fixed (S := S) β D h (fun s ↦
      tkSpinF v₁ v₂ v₃ s * (Spin.toReal (s b) * Spin.toReal (s a))) :=
    fun _ _ ↦ by congr 1; ext s; ring
  dsimp only [tkSpinF] at hcomm
  have hv1 : ∀ z, z ≠ v₁ → nu0Fixed (S := S) β D h (fun s ↦
      (Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)) *
        (Spin.toReal (s v₁) * Spin.toReal (s z))) =
      if z = v₂ then 0 else if z = v₃ then constF S β D h else constG S β D h := fun z hz1 ↦ by
    by_cases hz2 : z = v₂; · subst z; simp [h12z]
    · by_cases hz3 : z = v₃; · subst z; simp [hz2, h13]
      · simp [hz2, hz3, (hgx z hz1 hz2 hz3).1]
  have hv2 : ∀ z, z ≠ v₁ → z ≠ v₂ → nu0Fixed (S := S) β D h (fun s ↦
      (Spin.toReal (s v₁) * Spin.toReal (s v₃) - Spin.toReal (s v₂) * Spin.toReal (s v₃)) *
        (Spin.toReal (s v₂) * Spin.toReal (s z))) =
      if z = v₃ then -constF S β D h else -constG S β D h := fun z hz1 hz2 ↦ by
    by_cases hz3 : z = v₃; · subst z; simp [h23]
    · simp [hz3, (hgx z hz1 hz2 hz3).2]
  by_cases hx1 : x = v₁
  · subst x; by_cases hy1 : y = v₁
    · subst y; simp [h11, h₁₂, h₁₃]
    · rw [hv1 y hy1]; by_cases hy2 : y = v₂ <;> by_cases hy3 : y = v₃ <;>
        simp [h₁₂, h₁₂.symm, h₁₃, h₁₃.symm, h₂₃, h₂₃.symm, hy1, hy2, hy3]
  · by_cases hy1 : y = v₁
    · subst y; rw [hcomm, hv1 x hx1]; by_cases hx2 : x = v₂ <;> by_cases hx3 : x = v₃ <;>
        simp [h₁₂, h₁₂.symm, h₁₃, h₁₃.symm, h₂₃, h₂₃.symm, hx1, hx2, hx3]
    · by_cases hx2 : x = v₂
      · subst x; by_cases hy2 : y = v₂
        · subst y; simp [h22, h₁₂.symm, h₂₃]
        · rw [hv2 y hy1 hy2]; by_cases hy3 : y = v₃ <;>
            simp [h₁₂.symm, h₁₃.symm, h₂₃, h₂₃.symm, hy1, hy2, hy3]
      · by_cases hy2 : y = v₂
        · subst y; rw [hcomm, hv2 x hx1 hx2]; by_cases hx3 : x = v₃ <;>
            simp [h₁₂.symm, h₁₃.symm, h₂₃, h₂₃.symm, hx1, hx2, hx3]
        · have hz := hsym x y (by rw [show {x, y} ∩ ({v₁, v₂} : Finset (Fin m)) = ∅ from by
            ext z; simp [hx1, hx2, hy1, hy2], Finset.card_empty]; decide)
          simp [hz, hx1, hx2, hy1, hy2]

/-- Explicit $\nu_0$ point evaluations of the `S_k` last-spin factor on `(v₁, v₁)`, `(v₂, v₂)`,
`(v₁, x)`, and `(v₂, x)` for `x ∉ {v₁, v₂}`. -/
theorem nu0Fixed_sk_eval {S m : ℕ} (β D h : ℝ) {v₁ v₂ : Fin m} (h₁₂ : v₁ ≠ v₂) :
    nu0Fixed (S := S) β D h (fun s ↦
        ((Spin.toReal (s v₁)) ^ 2 - (Spin.toReal (s v₂)) ^ 2) *
          (Spin.toReal (s v₁) * Spin.toReal (s v₁))) = constD S β D h ∧
    nu0Fixed (S := S) β D h (fun s ↦
        ((Spin.toReal (s v₁)) ^ 2 - (Spin.toReal (s v₂)) ^ 2) *
          (Spin.toReal (s v₂) * Spin.toReal (s v₂))) = -constD S β D h ∧
    (∀ x : Fin m, x ≠ v₁ → x ≠ v₂ →
      nu0Fixed (S := S) β D h (fun s ↦
          ((Spin.toReal (s v₁)) ^ 2 - (Spin.toReal (s v₂)) ^ 2) *
            (Spin.toReal (s v₁) * Spin.toReal (s x))) = constE S β D h ∧
      nu0Fixed (S := S) β D h (fun s ↦
          ((Spin.toReal (s v₁)) ^ 2 - (Spin.toReal (s v₂)) ^ 2) *
            (Spin.toReal (s v₂) * Spin.toReal (s x))) = -constE S β D h) := by
  have h11 : nu0Fixed (S := S) β D h
      (fun s ↦ skSpinF v₁ v₂ s * (Spin.toReal (s v₁) * Spin.toReal (s v₁))) = constD S β D h :=
    (nu0Fixed_reindex_eq' β D h (emb2' h₁₂) (fun s ↦ skSpinF 0 1 s * (Spin.toReal (s 0)) ^ 2) _
      fun s ↦ by simp [skSpinF, emb2', sq]; rfl).trans (constD_def S β D h).symm
  have h22 : nu0Fixed (S := S) β D h
      (fun s ↦ skSpinF v₁ v₂ s * (Spin.toReal (s v₂) * Spin.toReal (s v₂))) = -constD S β D h :=
    (nu0Fixed_swap_neg' β D h (Equiv.swap v₁ v₂) (skSpinF v₁ v₂)
      (fun s ↦ Spin.toReal (s v₂) * Spin.toReal (s v₂))
      (fun s ↦ Spin.toReal (s v₁) * Spin.toReal (s v₁))
      (fun s ↦ by simp [skSpinF]) fun s ↦ by simp).trans (by rw [h11])
  dsimp only [skSpinF] at h11 h22
  have hsym := (lem_symmetry_constant_T1S1_sk (S := S) β D h h₁₂).2
  refine ⟨h11, h22, fun z hz1 hz2 ↦ ?_⟩
  have h1z : nu0Fixed (S := S) β D h
      (fun s ↦ skSpinF v₁ v₂ s * (Spin.toReal (s v₁) * Spin.toReal (s z))) = constE S β D h :=
    (nu0Fixed_reindex_eq' β D h (emb3' h₁₂ hz1.symm hz2.symm) (fun s ↦
      skSpinF 0 1 s * (Spin.toReal (s 0) * Spin.toReal (s 2))) _ fun _ ↦ rfl).trans
      (constE_def S β D h).symm
  dsimp only [skSpinF] at h1z
  exact ⟨h1z, by linarith [hsym z hz1 hz2, h1z]⟩

/-- Closed-form $\nu_0$ evaluation of the `S_k` last-spin factor against $\epsilon_{x, y}$ for
all replica pairs `(x, y)`. -/
theorem nu0Fixed_sk_mul_spinProd {S m : ℕ} (β D h : ℝ) {v₁ v₂ : Fin m}
    (h₁₂ : v₁ ≠ v₂) (x y : Fin m) :
    nu0Fixed (S := S) β D h (fun s ↦
      ((Spin.toReal (s v₁)) ^ 2 - (Spin.toReal (s v₂)) ^ 2) *
        (Spin.toReal (s x) * Spin.toReal (s y))) =
      (if x = v₁ ∧ y = v₁ then constD S β D h else 0) -
      (if x = v₂ ∧ y = v₂ then constD S β D h else 0) +
      (if (x = v₁ ∧ y ≠ v₁ ∧ y ≠ v₂) ∨ (y = v₁ ∧ x ≠ v₁ ∧ x ≠ v₂) then constE S β D h else 0) -
      (if (x = v₂ ∧ y ≠ v₁ ∧ y ≠ v₂) ∨ (y = v₂ ∧ x ≠ v₁ ∧ x ≠ v₂) then constE S β D h else 0) := by
  rcases nu0Fixed_sk_eval (S := S) β D h h₁₂ with ⟨h11, h22, hex⟩
  have hsym := (lem_symmetry_constant_T1S1_sk (S := S) β D h h₁₂).1
  have h12z := hsym v₁ v₂ (by rw [Finset.inter_self, Finset.card_pair h₁₂]; decide)
  have hcomm : ∀ a b, nu0Fixed (S := S) β D h (fun s ↦ skSpinF v₁ v₂ s *
      (Spin.toReal (s a) * Spin.toReal (s b))) = nu0Fixed (S := S) β D h (fun s ↦
      skSpinF v₁ v₂ s * (Spin.toReal (s b) * Spin.toReal (s a))) :=
    fun _ _ ↦ by congr 1; ext s; ring
  dsimp only [skSpinF] at hcomm
  by_cases hx1 : x = v₁ <;> by_cases hy1 : y = v₁
  · subst x y; simp [h11, h₁₂]
  · subst x; by_cases hy2 : y = v₂ <;> simp [h12z, h₁₂, h₁₂.symm, hy1, hy2,
      fun h0 ↦ (hex y hy1 h0).1]
  · subst y; rw [hcomm]; by_cases hx2 : x = v₂ <;> simp [h12z, h₁₂, h₁₂.symm, hx1, hx2,
      fun h0 ↦ (hex x hx1 h0).1]
  · by_cases hx2 : x = v₂
    · subst x; by_cases hy2 : y = v₂
      · subst y; simp [h22, h₁₂.symm]
      · simp [(hex y hy1 hy2).2, h₁₂.symm, hy1, hy2]
    · by_cases hy2 : y = v₂
      · subst y; rw [hcomm]; simp [(hex x hx1 hx2).2, h₁₂.symm, hx1, hx2]
      · have hz := hsym x y (by rw [show {x, y} ∩ ({v₁, v₂} : Finset (Fin m)) = ∅ from by
          ext z; simp [hx1, hx2, hy1, hy2], Finset.card_empty]; decide)
        simp [hz, hx1, hx2, hy1, hy2]

/-! ### 2. Decoupled Pair Correlations (`nu0_basisLastSpinFactor_{tk,sk}_mul`) -/

private lemma nu0_lastSpinFun_mul_basisFactor {N S n M : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (F : (Fin M → Spin S) → ℝ) (eval : Fin M → Fin M → ℝ)
    (hconst : ∀ c : ℝ, nu0Fixed (S := S) β D h (fun s ↦ F s * c) = 0)
    (hpair : ∀ x y : Fin M,
      nu0Fixed (S := S) β D h (fun s ↦ F s * (Spin.toReal (s x) * Spin.toReal (s y))) = eval x y)
    (e : Fin n ↪ Fin M) (idx : BasisIdx n) (c₁ c₂ : Fin M) :
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    nu0 (N := N) (S := S) hN β D h (fun σ : Fin M → Config N S ↦
        F (fun r ↦ σ r (lastSiteIdx hN)) * basisLastSpinFactor hN p q e idx c₁ c₂ σ) =
      match idx with
      | .tkl pair' => eval (e pair'.1.1) (e pair'.1.2) - eval (e pair'.1.1) c₂ -
          eval c₁ (e pair'.1.2) + eval c₁ c₂
      | .tk k => eval (e k) c₂ - eval c₁ c₂
      | .t => eval c₁ c₂
      | .sk k => eval (e k) (e k) - eval c₁ c₁
      | .s => eval c₁ c₁ := by
  dsimp only
  have hsp : ∀ x y : Fin M, nu0 (N := N) (S := S) hN β D h (fun σ : Fin M → Config N S ↦
      F (fun r ↦ σ r (lastSiteIdx hN)) * lastSpinProd hN x y σ) = eval x y := fun x y ↦ by
    simpa only [lastSpinProd_def, lastSpin_def, lastSiteIdx_def] using
      (nu0_lastSpin_eq hN β D h (fun s ↦ F s * (Spin.toReal (s x) * Spin.toReal (s y)))).trans
        (hpair x y)
  have hc : ∀ c : ℝ, nu0 (N := N) (S := S) hN β D h (fun σ : Fin M → Config N S ↦
      F (fun r ↦ σ r (lastSiteIdx hN)) * c) = 0 :=
    fun c ↦ (nu0_lastSpin_eq hN β D h (fun s ↦ F s * c)).trans (hconst c)
  cases idx with
  | tkl pair' =>
    rw [show (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * basisLastSpinFactor hN _ _ e (.tkl pair')
        c₁ c₂ σ) = fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * lastSpinProd hN (e pair'.1.1)
        (e pair'.1.2) σ - F (fun r ↦ σ r (lastSiteIdx hN)) * lastSpinProd hN (e pair'.1.1) c₂ σ -
        F (fun r ↦ σ r (lastSiteIdx hN)) * lastSpinProd hN c₁ (e pair'.1.2) σ +
        F (fun r ↦ σ r (lastSiteIdx hN)) * lastSpinProd hN c₁ c₂ σ from funext fun σ ↦ by
      rw [basisLastSpinFactor_tkl]; ring, nu0_add, nu0_sub, nu0_sub, hsp, hsp, hsp, hsp]
  | tk k =>
    rw [show (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * basisLastSpinFactor hN _ _ e (.tk k)
        c₁ c₂ σ) = fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * lastSpinProd hN (e k) c₂ σ -
        F (fun r ↦ σ r (lastSiteIdx hN)) * lastSpinProd hN c₁ c₂ σ from funext fun σ ↦ by
      rw [basisLastSpinFactor_tk]; ring, nu0_sub, hsp, hsp]
  | t =>
    rw [show (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * basisLastSpinFactor hN _ _ e .t c₁ c₂ σ) =
        fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * lastSpinProd hN c₁ c₂ σ -
          F (fun r ↦ σ r (lastSiteIdx hN)) * fixedPointQ S β D h from funext fun σ ↦ by
      rw [basisLastSpinFactor_t]; ring, nu0_sub, hsp, hc, sub_zero]
  | sk k =>
    rw [show (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * basisLastSpinFactor hN _ _ e (.sk k)
        c₁ c₂ σ) = fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * lastSpinProd hN (e k) (e k) σ -
        F (fun r ↦ σ r (lastSiteIdx hN)) * lastSpinProd hN c₁ c₁ σ from funext fun σ ↦ by
      rw [basisLastSpinFactor_sk]; ring, nu0_sub, hsp, hsp]
  | s =>
    rw [show (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * basisLastSpinFactor hN _ _ e .s c₁ c₂ σ) =
        fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * lastSpinProd hN c₁ c₁ σ -
          F (fun r ↦ σ r (lastSiteIdx hN)) * fixedPointP S β D h from funext fun σ ↦ by
      rw [basisLastSpinFactor_s]; ring, nu0_sub, hsp, hc, sub_zero]

lemma freshR1_inj {n L : ℕ} {u v : Fin L} (h : freshR1 n L u = freshR1 n L v) :
    u = v := Fin.ext (by
  have h1 : (freshR1 n L u).1 = n + 2 * u.1 := rfl
  have h2 : (freshR1 n L v).1 = n + 2 * v.1 := rfl
  have := congrArg Fin.val h; omega)

lemma freshR2_inj {n L : ℕ} {u v : Fin L} (h : freshR2 n L u = freshR2 n L v) :
    u = v := Fin.ext (by
  have h1 : (freshR2 n L u).1 = n + 2 * u.1 + 1 := rfl
  have h2 : (freshR2 n L v).1 = n + 2 * v.1 + 1 := rfl
  have := congrArg Fin.val h; omega)

lemma freshR1_ne_freshR2 {n L : ℕ} (u v : Fin L) :
    freshR1 n L u ≠ freshR2 n L v := fun h ↦ by
  have h1 : (freshR1 n L u).1 = n + 2 * u.1 := rfl
  have h2 : (freshR2 n L v).1 = n + 2 * v.1 + 1 := rfl
  have := congrArg Fin.val h; omega

lemma freshR1_not_range' {n L : ℕ} (v : Fin L) :
    freshR1 n L v ∉ Set.range (freshEmb n L) := fun ⟨k, hk⟩ ↦ by
  have h1 : (freshEmb n L k).1 = k.1 := rfl
  have h2 : (freshR1 n L v).1 = n + 2 * v.1 := rfl
  have := congrArg Fin.val hk; have := k.isLt; omega

lemma freshR2_not_range' {n L : ℕ} (v : Fin L) :
    freshR2 n L v ∉ Set.range (freshEmb n L) := fun ⟨k, hk⟩ ↦ by
  have h1 : (freshEmb n L k).1 = k.1 := rfl
  have h2 : (freshR2 n L v).1 = n + 2 * v.1 + 1 := rfl
  have := congrArg Fin.val hk; have := k.isLt; omega

/-- Decoupled pair correlation for `.tk k₀`: for `u ≠ v₀`, $\nu_0(\epsilon(v_0)\epsilon(u))$
equals `constG` when `factors.get u = .tk k₀`, `constH` when `factors.get u = .sk k₀`, and `0`
otherwise. -/
theorem nu0_basisLastSpinFactor_tk_mul {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (factors : List (BasisIdx n)) {v₀ u : Fin factors.length} (huv : u ≠ v₀) {k₀ : Fin n}
    (hv₀_eq : factors.get v₀ = .tk k₀) :
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
        basisLastSpinFactor hN p q (freshEmb n factors.length) (factors.get v₀)
            (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
          basisLastSpinFactor hN p q (freshEmb n factors.length) (factors.get u)
            (freshR1 n factors.length u) (freshR2 n factors.length u) σ) =
      if factors.get u = .tk k₀ then constG S β D h
      else if factors.get u = .sk k₀ then constH S β D h
      else 0 := by
  dsimp only; let L := factors.length; let e := freshEmb n L
  let v₁ := e k₀; let v₂ := freshR1 n L v₀; let v₃ := freshR2 n L v₀
  let c₁ := freshR1 n L u; let c₂ := freshR2 n L u
  have h12 : v₁ ≠ v₂ := fun h0 ↦ freshR1_not_range' v₀ ⟨k₀, h0⟩
  have h13 : v₁ ≠ v₃ := fun h0 ↦ freshR2_not_range' v₀ ⟨k₀, h0⟩
  have h23 : v₂ ≠ v₃ := freshR1_ne_freshR2 v₀ v₀
  have hne : ∀ k : Fin n, e k ≠ v₂ ∧ e k ≠ v₃ :=
    fun k ↦ ⟨fun h0 ↦ freshR1_not_range' v₀ ⟨k, h0⟩, fun h0 ↦ freshR2_not_range' v₀ ⟨k, h0⟩⟩
  have hc11 : c₁ ≠ v₁ := fun h0 ↦ freshR1_not_range' u ⟨k₀, h0.symm⟩
  have hc12 : c₁ ≠ v₂ := fun h0 ↦ huv (freshR1_inj h0)
  have hc13 : c₁ ≠ v₃ := freshR1_ne_freshR2 u v₀
  have hc21 : c₂ ≠ v₁ := fun h0 ↦ freshR2_not_range' u ⟨k₀, h0.symm⟩
  have hc22 : c₂ ≠ v₂ := (freshR1_ne_freshR2 v₀ u).symm
  have hc23 : c₂ ≠ v₃ := fun h0 ↦ huv (freshR2_inj h0)
  have hF_const : ∀ c : ℝ, nu0Fixed (S := S) β D h (fun s ↦ tkSpinF v₁ v₂ v₃ s * c) = 0 :=
    fun c ↦ nu0Fixed_eq_zero_of_neg_comp' β D h (Equiv.swap v₁ v₂) _ fun s ↦ by
      simp [tkSpinF, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]; ring
  rw [show (fun σ ↦ basisLastSpinFactor hN _ _ e (factors.get v₀) v₂ v₃ σ * _) = fun σ ↦
      tkSpinF v₁ v₂ v₃ (fun r ↦ σ r (lastSiteIdx hN)) * basisLastSpinFactor hN
        (fixedPointP S β D h) (fixedPointQ S β D h) e (factors.get u) c₁ c₂ σ from
      funext fun σ ↦ by
        rw [hv₀_eq, basisLastSpinFactor_tk]
        simp only [tkSpinF, lastSpinProd_def, lastSpin_def, lastSiteIdx_def]; rfl,
    nu0_lastSpinFun_mul_basisFactor hN β D h (tkSpinF v₁ v₂ v₃) _ hF_const
      (nu0Fixed_tk_mul_spinProd β D h h12 h13 h23) e (factors.get u) c₁ c₂]
  have h1eq : ∀ k : Fin n, e k = v₁ ↔ k = k₀ := fun k ↦ e.injective.eq_iff
  cases hu_eq : factors.get u with
  | tkl pair' =>
    simp only [hne, hc11, hc12, hc13, hc21, hc22, hc23, h1eq, false_and, and_false, or_self,
      ↓reduceIte, ne_eq, not_false_eq_true, and_true, reduceCtorEq]
    by_cases h1 : pair'.1.1 = k₀ <;> by_cases h2 : pair'.1.2 = k₀
    · exact False.elim (pair'.2.ne (h1.trans h2.symm))
    all_goals simp [h1, h2]
  | tk k => simp [(hne k).1, (hne k).2, hc11, hc12, hc21, hc22, hc23, h1eq k]
  | t => simp [hc11, hc12, hc21, hc22]
  | sk k => simp [(hne k).1, (hne k).2, hc11, hc12, h1eq k]
  | s => simp [hc11, hc12]

/-- Decoupled pair correlation for `.sk k₀`: for `u ≠ v₀`, $\nu_0(\epsilon(v_0)\epsilon(u))$
equals `constD` when `factors.get u = .sk k₀`, `constE` when `factors.get u = .tk k₀`, and `0`
otherwise. -/
theorem nu0_basisLastSpinFactor_sk_mul {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (factors : List (BasisIdx n)) {v₀ u : Fin factors.length} (huv : u ≠ v₀) {k₀ : Fin n}
    (hv₀_eq : factors.get v₀ = .sk k₀) :
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
        basisLastSpinFactor hN p q (freshEmb n factors.length) (factors.get v₀)
            (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
          basisLastSpinFactor hN p q (freshEmb n factors.length) (factors.get u)
            (freshR1 n factors.length u) (freshR2 n factors.length u) σ) =
      if factors.get u = .sk k₀ then constD S β D h
      else if factors.get u = .tk k₀ then constE S β D h
      else 0 := by
  dsimp only; let L := factors.length; let e := freshEmb n L
  let v₁ := e k₀; let v₂ := freshR1 n L v₀; let v₃ := freshR2 n L v₀
  let c₁ := freshR1 n L u; let c₂ := freshR2 n L u
  have h12 : v₁ ≠ v₂ := fun h0 ↦ freshR1_not_range' v₀ ⟨k₀, h0⟩
  have hne : ∀ k : Fin n, e k ≠ v₂ := fun k h0 ↦ freshR1_not_range' v₀ ⟨k, h0⟩
  have hc11 : c₁ ≠ v₁ := fun h0 ↦ freshR1_not_range' u ⟨k₀, h0.symm⟩
  have hc12 : c₁ ≠ v₂ := fun h0 ↦ huv (freshR1_inj h0)
  have hc21 : c₂ ≠ v₁ := fun h0 ↦ freshR2_not_range' u ⟨k₀, h0.symm⟩
  have hc22 : c₂ ≠ v₂ := (freshR1_ne_freshR2 v₀ u).symm
  have hF_const : ∀ c : ℝ, nu0Fixed (S := S) β D h (fun s ↦ skSpinF v₁ v₂ s * c) = 0 := fun c ↦
    nu0Fixed_eq_zero_of_neg_comp' β D h (Equiv.swap v₁ v₂) _ fun s ↦ by simp [skSpinF]; ring
  rw [show (fun σ ↦ basisLastSpinFactor hN _ _ e (factors.get v₀) v₂ v₃ σ * _) = fun σ ↦
      skSpinF v₁ v₂ (fun r ↦ σ r (lastSiteIdx hN)) * basisLastSpinFactor hN
        (fixedPointP S β D h) (fixedPointQ S β D h) e (factors.get u) c₁ c₂ σ from
      funext fun σ ↦ by
        rw [hv₀_eq, basisLastSpinFactor_sk]
        simp only [skSpinF, lastSpinProd_def, lastSpin_def, lastSiteIdx_def, sq]; rfl,
    nu0_lastSpinFun_mul_basisFactor hN β D h (skSpinF v₁ v₂) _ hF_const
      (nu0Fixed_sk_mul_spinProd β D h h12) e (factors.get u) c₁ c₂]
  have h1eq : ∀ k : Fin n, e k = v₁ ↔ k = k₀ := fun k ↦ e.injective.eq_iff
  cases hu_eq : factors.get u with
  | tkl pair' =>
    simp only [hne, hc11, hc12, hc21, hc22, h1eq, false_and, and_false, or_self, ↓reduceIte,
      ne_eq, not_false_eq_true, and_true, reduceCtorEq]
    by_cases h1 : pair'.1.1 = k₀ <;> by_cases h2 : pair'.1.2 = k₀
    · exact False.elim (pair'.2.ne (h1.trans h2.symm))
    all_goals simp [h1, h2]
  | tk k => simp [hne k, hc11, hc12, hc21, hc22, h1eq k]
  | t => simp [hc11, hc12, hc21, hc22]
  | sk k => simp [hne k, hc11, hc12, h1eq k]
  | s => simp [hc11, hc12]


end Papers.arxiv_2312_15774
