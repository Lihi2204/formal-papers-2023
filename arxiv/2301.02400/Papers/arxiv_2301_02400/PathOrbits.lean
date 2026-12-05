module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Ghosh, Sudhan Majhi, Shubhabrata
   Paul, "A Direct Construction of Optimal 2D-ZCACS with Flexible Array Size and Large Set
   Size", arXiv:2301.02400 (v1), https://arxiv.org/abs/2301.02400. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02400.PhaseDiffs
import Mathlib.Tactic.Linarith

/-!
# Path-Prefix Orbit Cancellation for Matched-Root Correlation Sums (`arXiv:2301.02400v1`)

This module proves that for any fixed constituent index $\theta \in \Theta$ and matched root
digits along $\pi_i(0)$ (respectively $\sigma_j(0)$), the shifted pair sums with nonzero row
shift $\tau_1 \neq 0$ (respectively nonzero column shift $\tau_2 \neq 0$) cancel by partitioning
over the earliest disagreement edge along $\pi_{i_0}$ (respectively $\sigma_{j_0}$).

## Main declarations

* `cccArrayA_off_zero_lag_sum_row`: cancellation for $\tau_1 \neq 0$ over row-index pairs
  agreeing on all root digits $\gamma_{i, \pi_i(0)}$.
* `cccArrayA_off_zero_lag_sum_col`: cancellation for $\tau_2 \neq 0$ over column-index pairs
  agreeing on all root digits $\mu_{j, \sigma_j(0)}$.

## Source correspondence

* `sn-article.tex`:
  - Proof infrastructure for Section 2, Lemma 3 (`\label{KB}`, `sn-article.tex:336-342`).

## Formalization Notes

None (path-prefix orbit cancellation holds for all $k_i, r_j \ge 1$).
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2301_02400

section PathOrbitSums

/-- Cancellation of fixed-`θ` row-shifted correlation sums for `τ₁ ≠ 0` when all row root
digits `γ_{i, π_i(0)}` and column root digits `μ_{j, σ_j(0)}` agree. -/
theorem cccArrayA_off_zero_lag_sum_row {a b : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (t t' θ : Fin (alphaVal p k q r))
    (μ₁ μ₂ : Fin (innerColLen q n))
    (hroot_col : ∀ j : Fin b,
      innerColCoord q n hq μ₁ j (σ j ⟨0, hn j⟩) = innerColCoord q n hq μ₂ j (σ j ⟨0, hn j⟩))
    (τ₁ : ℤ) (hτ₁ : τ₁ ≠ 0) :
    (∑ γ ∈ Finset.univ.filter (fun γ : Fin (innerRowLen p m) × Fin (innerRowLen p m) ↦
        (γ.2 : ℤ) = (γ.1 : ℤ) + τ₁ ∧
          ∀ i : Fin a, innerRowCoord p m hp γ.1 i (π i ⟨0, hm i⟩) =
            innerRowCoord p m hp γ.2 i (π i ⟨0, hm i⟩)),
      cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ.1 μ₁ *
        star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ.2 μ₂)) = 0 := by
  classical
  have hlam : 0 < lambdaVal p q := lambdaVal_pos hp hq
  let S := Finset.univ.filter (fun γ : Fin (innerRowLen p m) × Fin (innerRowLen p m) ↦
    (γ.2 : ℤ) = (γ.1 : ℤ) + τ₁ ∧
      ∀ i : Fin a, innerRowCoord p m hp γ.1 i (π i ⟨0, hm i⟩) =
        innerRowCoord p m hp γ.2 i (π i ⟨0, hm i⟩))
  let P (i₀ : Fin a) (e₀ : Fin (m i₀ - 1))
      (γ : Fin (innerRowLen p m) × Fin (innerRowLen p m)) : Prop :=
    (∀ i : Fin a, i < i₀ → innerRowCoord p m hp γ.1 i = innerRowCoord p m hp γ.2 i) ∧
    (∀ e' : Fin (m i₀ - 1), e'.val ≤ e₀.val →
      innerRowCoord p m hp γ.1 i₀ (π i₀ ⟨e'.val, Nat.lt_of_lt_pred e'.isLt⟩) =
        innerRowCoord p m hp γ.2 i₀ (π i₀ ⟨e'.val, Nat.lt_of_lt_pred e'.isLt⟩)) ∧
    innerRowCoord p m hp γ.1 i₀ (π i₀ ⟨e₀.val + 1, Nat.add_lt_of_lt_sub e₀.isLt⟩) ≠
      innerRowCoord p m hp γ.2 i₀ (π i₀ ⟨e₀.val + 1, Nat.add_lt_of_lt_sub e₀.isLt⟩)
  have hcov : ∀ γ ∈ S, ∃! p₀ : (Σ i₀ : Fin a, Fin (m i₀ - 1)), P p₀.1 p₀.2 γ := by
    intro γ hγ
    have hγ' := (Finset.mem_filter.mp hγ).2
    have hne_row : γ.1 ≠ γ.2 := fun heq ↦ hτ₁ (by rw [heq] at hγ'; omega)
    have hne_coord : innerRowCoord p m hp γ.1 ≠ innerRowCoord p m hp γ.2 := by
      intro heq
      refine hne_row ((innerRowEquiv p m hp).injective (funext fun i ↦ funext fun e ↦ ?_))
      rw [innerRowEquiv_apply, innerRowEquiv_apply]
      exact congrFun (congrFun heq i) e
    have hex_i : ∃ i : Fin a, innerRowCoord p m hp γ.1 i ≠ innerRowCoord p m hp γ.2 i := by
      by_contra hall
      push Not at hall
      exact hne_coord (funext hall)
    let I : Finset (Fin a) := Finset.univ.filter fun i ↦
      innerRowCoord p m hp γ.1 i ≠ innerRowCoord p m hp γ.2 i
    have hIne : I.Nonempty := by
      rcases hex_i with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := I.min' hIne
    have hi₀_mem := I.min'_mem hIne
    have hi₀_ne : innerRowCoord p m hp γ.1 i₀ ≠ innerRowCoord p m hp γ.2 i₀ :=
      (Finset.mem_filter.mp hi₀_mem).2
    obtain ⟨e₀, he₀_pref, he₀_ne⟩ := exists_perm_edge_of_root_eq_and_ne (hm i₀) (π i₀)
      (innerRowCoord p m hp γ.1 i₀) (innerRowCoord p m hp γ.2 i₀) (hγ'.2 i₀) hi₀_ne
    refine ⟨⟨i₀, e₀⟩, ⟨fun i hi ↦ ?_, he₀_pref, he₀_ne⟩, ?_⟩
    · by_contra hdiff
      have hmem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
      exact not_lt_of_ge (I.min'_le i hmem) hi
    · rintro ⟨i₁, e₁⟩ ⟨hi₁_pref, he₁_pref, he₁_ne⟩
      have hi_eq : i₁ = i₀ := by
        rcases lt_trichotomy i₁ i₀ with hlt | rfl | hgt
        · exfalso
          have hmem : i₁ ∈ I := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun h ↦ he₁_ne (congrFun h _)⟩
          exact not_lt_of_ge (I.min'_le i₁ hmem) hlt
        · rfl
        · exfalso
          exact hi₀_ne (hi₁_pref i₀ hgt)
      subst hi_eq
      have he_eq : e₁ = e₀ := by
        apply Fin.ext
        rcases lt_trichotomy e₁.val e₀.val with hlt | heq | hgt
        · exfalso
          have hle : e₁.val + 1 ≤ e₀.val := hlt
          let e' : Fin (m i₀ - 1) := ⟨e₁.val + 1, by omega⟩
          have h := he₀_pref e' hle
          exact he₁_ne h
        · exact heq
        · exfalso
          have hle : e₀.val + 1 ≤ e₁.val := hgt
          let e' : Fin (m i₀ - 1) := ⟨e₀.val + 1, by omega⟩
          have h := he₁_pref e' hle
          exact he₀_ne h
      subst he_eq
      rfl
  have hpart :
      (∑ γ ∈ S, cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ.1 μ₁ *
        star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ.2 μ₂)) =
      ∑ p₀ : (Σ i₀ : Fin a, Fin (m i₀ - 1)),
        ∑ γ ∈ S.filter (fun γ ↦ P p₀.1 p₀.2 γ),
          cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ.1 μ₁ *
            star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ.2 μ₂) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext γ
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hγ
        obtain ⟨p₀, hp₀, _⟩ := hcov γ hγ
        exact ⟨p₀, hγ, hp₀⟩
      · rintro ⟨_, hγ, _⟩
        exact hγ
    · rintro ⟨i₁, e₁⟩ _ ⟨i₂, e₂⟩ _ hne
      refine Finset.disjoint_left.mpr fun γ h₁ h₂ ↦ ?_
      have h1' := Finset.mem_filter.mp h₁
      have h2' := Finset.mem_filter.mp h₂
      obtain ⟨_, _, huniq⟩ := hcov γ h1'.1
      exact hne ((huniq ⟨i₁, e₁⟩ h1'.2).trans (huniq ⟨i₂, e₂⟩ h2'.2).symm)
  rw [hpart]
  refine Finset.sum_eq_zero fun ⟨i₀, e₀⟩ _ ↦ ?_
  let pos₀ := π i₀ ⟨e₀.val, Nat.lt_of_lt_pred e₀.isLt⟩
  let pos₁ := π i₀ ⟨e₀.val + 1, Nat.add_lt_of_lt_sub e₀.isLt⟩
  let act : Fin (p i₀) → (Fin (innerRowLen p m) × Fin (innerRowLen p m)) →
      Fin (innerRowLen p m) × Fin (innerRowLen p m) :=
    fun v γ ↦ (setRowDigit p m hp γ.1 i₀ pos₀ v, setRowDigit p m hp γ.2 i₀ pos₀ v)
  refine sum_eq_zero_of_fin_orbit (hp i₀) (S.filter (fun γ ↦ P i₀ e₀ γ)) _ act
    (fun v γ hγ ↦ ?_) (fun v γ₁ hγ₁ γ₂ hγ₂ heq ↦ ?_) (fun γ hγ ↦ ?_)
  · have hmem := (Finset.mem_filter.mp hγ).1
    have hP := (Finset.mem_filter.mp hγ).2
    have hS := (Finset.mem_filter.mp hmem).2
    have hpos₀ : innerRowCoord p m hp γ.1 i₀ pos₀ = innerRowCoord p m hp γ.2 i₀ pos₀ :=
      hP.2.1 e₀ (le_refl _)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_, ?_, ?_⟩
    · have hdiff := setRowDigit_diff_invariant p m hp i₀ pos₀ hpos₀ v
      have h1 : (γ.2.val : ℤ) - (γ.1.val : ℤ) = τ₁ := by linarith [hS.1]
      dsimp only [act]
      linarith
    · intro i
      by_cases hi : i = i₀
      · subst hi
        by_cases hp0 : π i ⟨0, hm i⟩ = pos₀
        · simp only [act, hp0, innerRowCoord_setRowDigit_self, hpos₀]
        · simp only [act, innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ hp0, hS.2 i]
      · simp only [act, innerRowCoord_setRowDigit_ne_block _ _ _ _ hi, hS.2 i]
    · intro i hi
      have hne : i ≠ i₀ := ne_of_lt hi
      funext e
      simp only [act, innerRowCoord_setRowDigit_ne_block _ _ _ _ hne]
      exact congrFun (hP.1 i hi) e
    · intro e' he'
      by_cases he : π i₀ ⟨e'.val, Nat.lt_of_lt_pred e'.isLt⟩ = pos₀
      · simp only [act, he, innerRowCoord_setRowDigit_self, hpos₀]
      · simp only [act, innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ he]
        exact hP.2.1 e' he'
    · have hne1 : pos₁ ≠ pos₀ := by
        intro heq
        have hval := congrArg Fin.val ((π i₀).injective heq)
        dsimp only at hval
        omega
      simp only [act, pos₁, innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ hne1]
      exact hP.2.2
  · have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    exact Prod.ext (setRowDigit_injective p m hp i₀ pos₀ v h1)
      (setRowDigit_injective p m hp i₀ pos₀ v h2)
  · have hmem := (Finset.mem_filter.mp hγ).1
    have hP := (Finset.mem_filter.mp hγ).2
    have hS := (Finset.mem_filter.mp hmem).2
    have hp2 : 2 ≤ p i₀ := two_le_of_fin_ne hP.2.2
    let δ : ℤ := (innerRowCoord p m hp γ.1 i₀ pos₁ : ℤ) -
      (innerRowCoord p m hp γ.2 i₀ pos₁ : ℤ)
    have hδ : ¬ ((p i₀ : ℤ) ∣ δ) := not_dvd_fin_sub hP.2.2
    have hpos_m : pos₀ ≠ π i₀ ⟨m i₀ - 1, Nat.sub_lt (hm i₀) zero_lt_one⟩ := by
      intro heq
      have hval := congrArg Fin.val ((π i₀).injective heq)
      dsimp only at hval
      have he0_lt := e₀.isLt
      omega
    have hpos₀ : innerRowCoord p m hp γ.1 i₀ pos₀ = innerRowCoord p m hp γ.2 i₀ pos₀ :=
      hP.2.1 e₀ (le_refl _)
    let baseInt : ℤ :=
      (mvfF p m q n hp hq π σ d c γ.1 μ₁ - mvfF p m q n hp hq π σ d c γ.2 μ₂) -
      ((lambdaVal p q / p i₀ : ℕ) : ℤ) * δ * (innerRowCoord p m hp γ.1 i₀ pos₀ : ℤ) +
      (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
        ((innerRowCoord p m hp γ.1 i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).1 i : ℤ) -
         (innerRowCoord p m hp γ.2 i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t').1 i : ℤ))) +
      (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
        ((innerColCoord q n hq μ₁ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).2 j : ℤ) -
         (innerColCoord q n hq μ₂ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t').2 j : ℤ)))
    have hsplit_eq : ∀ v : Fin (p i₀),
        aFun p m k q n r hp hq hm hn π σ d c dTheta t θ (act v γ).1 μ₁ -
        aFun p m k q n r hp hq hm hn π σ d c dTheta t' θ (act v γ).2 μ₂ =
        baseInt + ((lambdaVal p q / p i₀ : ℕ) : ℤ) * δ *
          (innerRowCoord p m hp (act v γ).1 i₀ pos₀ : ℤ) := by
      intro v
      have hmvf := mvfF_row_sub_setRowDigit p m q n hp hq hm π σ d c i₀ e₀ μ₁ μ₂ hP.2.1 v
      dsimp only [pos₀, pos₁, act] at hmvf ⊢
      rw [aFun_def, aFun_def]
      have htheta_row :
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp (setRowDigit p m hp γ.1 i₀ pos₀ v) i
              (π i ⟨0, hm i⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq θ).1 i : ℤ)) -
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp (setRowDigit p m hp γ.2 i₀ pos₀ v) i
              (π i ⟨0, hm i⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq θ).1 i : ℤ)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hroot_v : innerRowCoord p m hp (setRowDigit p m hp γ.1 i₀ pos₀ v) i (π i ⟨0, hm i⟩) =
            innerRowCoord p m hp (setRowDigit p m hp γ.2 i₀ pos₀ v) i (π i ⟨0, hm i⟩) := by
          by_cases hi : i = i₀
          · subst hi
            by_cases hp0 : π i ⟨0, hm i⟩ = pos₀
            · simp only [hp0, innerRowCoord_setRowDigit_self, hpos₀]
            · simp only [innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ hp0, hS.2 i]
          · simp only [innerRowCoord_setRowDigit_ne_block _ _ _ _ hi, hS.2 i]
        rw [hroot_v, sub_self]
      have htheta_col :
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ₁ j (σ j ⟨0, hn j⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq θ).2 j : ℤ)) -
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ₂ j (σ j ⟨0, hn j⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq θ).2 j : ℤ)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hroot_col j, sub_self]
      have ht_row :
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp (setRowDigit p m hp γ.1 i₀ pos₀ v) i
              (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t).1 i : ℤ)) -
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp (setRowDigit p m hp γ.2 i₀ pos₀ v) i
              (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t').1 i : ℤ)) =
          ∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            ((innerRowCoord p m hp γ.1 i
                (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t).1 i : ℤ) -
             (innerRowCoord p m hp γ.2 i
                (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t').1 i : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi
          rw [innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ hpos_m.symm,
            innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ hpos_m.symm]
          ring
        · rw [innerRowCoord_setRowDigit_ne_block _ _ _ _ hi,
            innerRowCoord_setRowDigit_ne_block _ _ _ _ hi]
          ring
      have ht_col :
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ₁ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t).2 j : ℤ)) -
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ₂ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t').2 j : ℤ)) =
          ∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            ((innerColCoord q n hq μ₁ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t).2 j : ℤ) -
             (innerColCoord q n hq μ₂ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t').2 j : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      dsimp only [baseInt, δ]
      linarith
    have hterm_eq : ∀ v : Fin (p i₀),
        cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ (act v γ).1 μ₁ *
          star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ (act v γ).2 μ₂) =
        InformationTheory.rootOfUnity (lambdaVal p q) hlam
          ((baseInt : ZMod (lambdaVal p q)) +
            ((lambdaVal p q / p i₀ : ℕ) : ZMod (lambdaVal p q)) * (δ : ZMod (lambdaVal p q)) *
              (((innerRowCoord p m hp (act v γ).1 i₀ pos₀).val : ℕ) :
                ZMod (lambdaVal p q))) := by
      intro v
      rw [cccArrayA_apply, cccArrayA_apply, omegaRoot_zpow_sub_eq, hsplit_eq v,
        Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    simp_rw [hterm_eq]
    exact sum_rootOfUnity_div_shift_zero (hp i₀) hp2 (dvd_lambdaVal_left p q i₀) hlam
      (baseInt : ZMod (lambdaVal p q)) hδ _
      ((innerRowCoord p m hp γ.1 i₀ pos₀).val : ZMod (p i₀))
      (fun v ↦ by
        simp only [act, innerRowCoord_setRowDigit_self, finAddMod_zmod])

/-- Cancellation of fixed-`θ` column-shifted correlation sums for `τ₂ ≠ 0` when all row root
digits `γ_{i, π_i(0)}` and column root digits `μ_{j, σ_j(0)}` agree. -/
theorem cccArrayA_off_zero_lag_sum_col {a b : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (t t' θ : Fin (alphaVal p k q r))
    (γ₁ γ₂ : Fin (innerRowLen p m))
    (hroot_row : ∀ i : Fin a,
      innerRowCoord p m hp γ₁ i (π i ⟨0, hm i⟩) = innerRowCoord p m hp γ₂ i (π i ⟨0, hm i⟩))
    (τ₂ : ℤ) (hτ₂ : τ₂ ≠ 0) :
    (∑ μ ∈ Finset.univ.filter (fun μ : Fin (innerColLen q n) × Fin (innerColLen q n) ↦
        (μ.2 : ℤ) = (μ.1 : ℤ) + τ₂ ∧
          ∀ j : Fin b, innerColCoord q n hq μ.1 j (σ j ⟨0, hn j⟩) =
            innerColCoord q n hq μ.2 j (σ j ⟨0, hn j⟩)),
      cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ.1 *
        star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ.2)) = 0 := by
  classical
  have hlam : 0 < lambdaVal p q := lambdaVal_pos hp hq
  let S := Finset.univ.filter (fun μ : Fin (innerColLen q n) × Fin (innerColLen q n) ↦
    (μ.2 : ℤ) = (μ.1 : ℤ) + τ₂ ∧
      ∀ j : Fin b, innerColCoord q n hq μ.1 j (σ j ⟨0, hn j⟩) =
        innerColCoord q n hq μ.2 j (σ j ⟨0, hn j⟩))
  let P (j₀ : Fin b) (o₀ : Fin (n j₀ - 1))
      (μ : Fin (innerColLen q n) × Fin (innerColLen q n)) : Prop :=
    (∀ j : Fin b, j < j₀ → innerColCoord q n hq μ.1 j = innerColCoord q n hq μ.2 j) ∧
    (∀ o' : Fin (n j₀ - 1), o'.val ≤ o₀.val →
      innerColCoord q n hq μ.1 j₀ (σ j₀ ⟨o'.val, Nat.lt_of_lt_pred o'.isLt⟩) =
        innerColCoord q n hq μ.2 j₀ (σ j₀ ⟨o'.val, Nat.lt_of_lt_pred o'.isLt⟩)) ∧
    innerColCoord q n hq μ.1 j₀ (σ j₀ ⟨o₀.val + 1, Nat.add_lt_of_lt_sub o₀.isLt⟩) ≠
      innerColCoord q n hq μ.2 j₀ (σ j₀ ⟨o₀.val + 1, Nat.add_lt_of_lt_sub o₀.isLt⟩)
  have hcov : ∀ μ ∈ S, ∃! p₀ : (Σ j₀ : Fin b, Fin (n j₀ - 1)), P p₀.1 p₀.2 μ := by
    intro μ hμ
    have hμ' := (Finset.mem_filter.mp hμ).2
    have hne_col : μ.1 ≠ μ.2 := fun heq ↦ hτ₂ (by rw [heq] at hμ'; omega)
    have hne_coord : innerColCoord q n hq μ.1 ≠ innerColCoord q n hq μ.2 := by
      intro heq
      refine hne_col ((innerColEquiv q n hq).injective (funext fun j ↦ funext fun o ↦ ?_))
      rw [innerColEquiv_apply, innerColEquiv_apply]
      exact congrFun (congrFun heq j) o
    have hex_j : ∃ j : Fin b, innerColCoord q n hq μ.1 j ≠ innerColCoord q n hq μ.2 j := by
      by_contra hall
      push Not at hall
      exact hne_coord (funext hall)
    let J : Finset (Fin b) := Finset.univ.filter fun j ↦
      innerColCoord q n hq μ.1 j ≠ innerColCoord q n hq μ.2 j
    have hJne : J.Nonempty := by
      rcases hex_j with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let j₀ := J.min' hJne
    have hj₀_mem := J.min'_mem hJne
    have hj₀_ne : innerColCoord q n hq μ.1 j₀ ≠ innerColCoord q n hq μ.2 j₀ :=
      (Finset.mem_filter.mp hj₀_mem).2
    obtain ⟨o₀, ho₀_pref, ho₀_ne⟩ := exists_perm_edge_of_root_eq_and_ne (hn j₀) (σ j₀)
      (innerColCoord q n hq μ.1 j₀) (innerColCoord q n hq μ.2 j₀) (hμ'.2 j₀) hj₀_ne
    refine ⟨⟨j₀, o₀⟩, ⟨fun j hj ↦ ?_, ho₀_pref, ho₀_ne⟩, ?_⟩
    · by_contra hdiff
      have hmem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
      exact not_lt_of_ge (J.min'_le j hmem) hj
    · rintro ⟨j₁, o₁⟩ ⟨hj₁_pref, ho₁_pref, ho₁_ne⟩
      have hj_eq : j₁ = j₀ := by
        rcases lt_trichotomy j₁ j₀ with hlt | rfl | hgt
        · exfalso
          have hmem : j₁ ∈ J := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun h ↦ ho₁_ne (congrFun h _)⟩
          exact not_lt_of_ge (J.min'_le j₁ hmem) hlt
        · rfl
        · exfalso
          exact hj₀_ne (hj₁_pref j₀ hgt)
      subst hj_eq
      have ho_eq : o₁ = o₀ := by
        apply Fin.ext
        rcases lt_trichotomy o₁.val o₀.val with hlt | heq | hgt
        · exfalso
          have hle : o₁.val + 1 ≤ o₀.val := hlt
          let o' : Fin (n j₀ - 1) := ⟨o₁.val + 1, by omega⟩
          have h := ho₀_pref o' hle
          exact ho₁_ne h
        · exact heq
        · exfalso
          have hle : o₀.val + 1 ≤ o₁.val := hgt
          let o' : Fin (n j₀ - 1) := ⟨o₀.val + 1, by omega⟩
          have h := ho₁_pref o' hle
          exact ho₀_ne h
      subst ho_eq
      rfl
  have hpart :
      (∑ μ ∈ S, cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ.1 *
        star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ.2)) =
      ∑ p₀ : (Σ j₀ : Fin b, Fin (n j₀ - 1)),
        ∑ μ ∈ S.filter (fun μ ↦ P p₀.1 p₀.2 μ),
          cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ μ.1 *
            star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ μ.2) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext μ
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hμ
        obtain ⟨p₀, hp₀, _⟩ := hcov μ hμ
        exact ⟨p₀, hμ, hp₀⟩
      · rintro ⟨_, hμ, _⟩
        exact hμ
    · rintro ⟨j₁, o₁⟩ _ ⟨j₂, o₂⟩ _ hne
      refine Finset.disjoint_left.mpr fun μ h₁ h₂ ↦ ?_
      have h1' := Finset.mem_filter.mp h₁
      have h2' := Finset.mem_filter.mp h₂
      obtain ⟨_, _, huniq⟩ := hcov μ h1'.1
      exact hne ((huniq ⟨j₁, o₁⟩ h1'.2).trans (huniq ⟨j₂, o₂⟩ h2'.2).symm)
  rw [hpart]
  refine Finset.sum_eq_zero fun ⟨j₀, o₀⟩ _ ↦ ?_
  let pos₀ := σ j₀ ⟨o₀.val, Nat.lt_of_lt_pred o₀.isLt⟩
  let pos₁ := σ j₀ ⟨o₀.val + 1, Nat.add_lt_of_lt_sub o₀.isLt⟩
  let act : Fin (q j₀) → (Fin (innerColLen q n) × Fin (innerColLen q n)) →
      Fin (innerColLen q n) × Fin (innerColLen q n) :=
    fun v μ ↦ (setColDigit q n hq μ.1 j₀ pos₀ v, setColDigit q n hq μ.2 j₀ pos₀ v)
  refine sum_eq_zero_of_fin_orbit (hq j₀) (S.filter (fun μ ↦ P j₀ o₀ μ)) _ act
    (fun v μ hμ ↦ ?_) (fun v μ₁ hμ₁ μ₂ hμ₂ heq ↦ ?_) (fun μ hμ ↦ ?_)
  · have hmem := (Finset.mem_filter.mp hμ).1
    have hP := (Finset.mem_filter.mp hμ).2
    have hS := (Finset.mem_filter.mp hmem).2
    have hpos₀ : innerColCoord q n hq μ.1 j₀ pos₀ = innerColCoord q n hq μ.2 j₀ pos₀ :=
      hP.2.1 o₀ (le_refl _)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_, ?_, ?_⟩
    · have hdiff := setColDigit_diff_invariant q n hq j₀ pos₀ hpos₀ v
      have h1 : (μ.2.val : ℤ) - (μ.1.val : ℤ) = τ₂ := by linarith [hS.1]
      dsimp only [act]
      linarith
    · intro j
      by_cases hj : j = j₀
      · subst hj
        by_cases hp0 : σ j ⟨0, hn j⟩ = pos₀
        · simp only [act, hp0, innerColCoord_setColDigit_self, hpos₀]
        · simp only [act, innerColCoord_setColDigit_ne_pos _ _ _ _ _ hp0, hS.2 j]
      · simp only [act, innerColCoord_setColDigit_ne_block _ _ _ _ hj, hS.2 j]
    · intro j hj
      have hne : j ≠ j₀ := ne_of_lt hj
      funext o
      simp only [act, innerColCoord_setColDigit_ne_block _ _ _ _ hne]
      exact congrFun (hP.1 j hj) o
    · intro o' ho'
      by_cases ho : σ j₀ ⟨o'.val, Nat.lt_of_lt_pred o'.isLt⟩ = pos₀
      · simp only [act, ho, innerColCoord_setColDigit_self, hpos₀]
      · simp only [act, innerColCoord_setColDigit_ne_pos _ _ _ _ _ ho]
        exact hP.2.1 o' ho'
    · have hne1 : pos₁ ≠ pos₀ := by
        intro heq
        have hval := congrArg Fin.val ((σ j₀).injective heq)
        dsimp only at hval
        omega
      simp only [act, pos₁, innerColCoord_setColDigit_ne_pos _ _ _ _ _ hne1]
      exact hP.2.2
  · have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    exact Prod.ext (setColDigit_injective q n hq j₀ pos₀ v h1)
      (setColDigit_injective q n hq j₀ pos₀ v h2)
  · have hmem := (Finset.mem_filter.mp hμ).1
    have hP := (Finset.mem_filter.mp hμ).2
    have hS := (Finset.mem_filter.mp hmem).2
    have hq2 : 2 ≤ q j₀ := two_le_of_fin_ne hP.2.2
    let δ : ℤ := (innerColCoord q n hq μ.1 j₀ pos₁ : ℤ) -
      (innerColCoord q n hq μ.2 j₀ pos₁ : ℤ)
    have hδ : ¬ ((q j₀ : ℤ) ∣ δ) := not_dvd_fin_sub hP.2.2
    have hpos_n : pos₀ ≠ σ j₀ ⟨n j₀ - 1, Nat.sub_lt (hn j₀) zero_lt_one⟩ := by
      intro heq
      have hval := congrArg Fin.val ((σ j₀).injective heq)
      dsimp only at hval
      have ho0_lt := o₀.isLt
      omega
    have hpos₀ : innerColCoord q n hq μ.1 j₀ pos₀ = innerColCoord q n hq μ.2 j₀ pos₀ :=
      hP.2.1 o₀ (le_refl _)
    let baseInt : ℤ :=
      (mvfF p m q n hp hq π σ d c γ₁ μ.1 - mvfF p m q n hp hq π σ d c γ₂ μ.2) -
      ((lambdaVal p q / q j₀ : ℕ) : ℤ) * δ * (innerColCoord q n hq μ.1 j₀ pos₀ : ℤ) +
      (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
        ((innerRowCoord p m hp γ₁ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).1 i : ℤ) -
         (innerRowCoord p m hp γ₂ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t').1 i : ℤ))) +
      (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
        ((innerColCoord q n hq μ.1 j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).2 j : ℤ) -
         (innerColCoord q n hq μ.2 j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t').2 j : ℤ)))
    have hsplit_eq : ∀ v : Fin (q j₀),
        aFun p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ (act v μ).1 -
        aFun p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ (act v μ).2 =
        baseInt + ((lambdaVal p q / q j₀ : ℕ) : ℤ) * δ *
          (innerColCoord q n hq (act v μ).1 j₀ pos₀ : ℤ) := by
      intro v
      have hmvf := mvfF_col_sub_setColDigit p m q n hp hq hn π σ d c j₀ o₀ γ₁ γ₂ hP.2.1 v
      dsimp only [pos₀, pos₁, act] at hmvf ⊢
      rw [aFun_def, aFun_def]
      have htheta_row :
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ₁ i (π i ⟨0, hm i⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq θ).1 i : ℤ)) -
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ₂ i (π i ⟨0, hm i⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq θ).1 i : ℤ)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hroot_row i, sub_self]
      have htheta_col :
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq (setColDigit q n hq μ.1 j₀ pos₀ v) j
              (σ j ⟨0, hn j⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq θ).2 j : ℤ)) -
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq (setColDigit q n hq μ.2 j₀ pos₀ v) j
              (σ j ⟨0, hn j⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq θ).2 j : ℤ)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hroot_v : innerColCoord q n hq (setColDigit q n hq μ.1 j₀ pos₀ v) j (σ j ⟨0, hn j⟩) =
            innerColCoord q n hq (setColDigit q n hq μ.2 j₀ pos₀ v) j (σ j ⟨0, hn j⟩) := by
          by_cases hj : j = j₀
          · subst hj
            by_cases hp0 : σ j ⟨0, hn j⟩ = pos₀
            · simp only [hp0, innerColCoord_setColDigit_self, hpos₀]
            · simp only [innerColCoord_setColDigit_ne_pos _ _ _ _ _ hp0, hS.2 j]
          · simp only [innerColCoord_setColDigit_ne_block _ _ _ _ hj, hS.2 j]
        rw [hroot_v, sub_self]
      have ht_row :
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ₁ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t).1 i : ℤ)) -
          (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ₂ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t').1 i : ℤ)) =
          ∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
            ((innerRowCoord p m hp γ₁ i
                (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t).1 i : ℤ) -
             (innerRowCoord p m hp γ₂ i
                (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t').1 i : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have ht_col :
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq (setColDigit q n hq μ.1 j₀ pos₀ v) j
              (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t).2 j : ℤ)) -
          (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq (setColDigit q n hq μ.2 j₀ pos₀ v) j
              (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
            ((thetaEquiv p k q r hp hq t').2 j : ℤ)) =
          ∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
            ((innerColCoord q n hq μ.1 j
                (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t).2 j : ℤ) -
             (innerColCoord q n hq μ.2 j
                (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
              ((thetaEquiv p k q r hp hq t').2 j : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = j₀
        · subst hj
          rw [innerColCoord_setColDigit_ne_pos _ _ _ _ _ hpos_n.symm,
            innerColCoord_setColDigit_ne_pos _ _ _ _ _ hpos_n.symm]
          ring
        · rw [innerColCoord_setColDigit_ne_block _ _ _ _ hj,
            innerColCoord_setColDigit_ne_block _ _ _ _ hj]
          ring
      dsimp only [baseInt, δ]
      linarith
    have hterm_eq : ∀ v : Fin (q j₀),
        cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ₁ (act v μ).1 *
          star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ₂ (act v μ).2) =
        InformationTheory.rootOfUnity (lambdaVal p q) hlam
          ((baseInt : ZMod (lambdaVal p q)) +
            ((lambdaVal p q / q j₀ : ℕ) : ZMod (lambdaVal p q)) * (δ : ZMod (lambdaVal p q)) *
              (((innerColCoord q n hq (act v μ).1 j₀ pos₀).val : ℕ) :
                ZMod (lambdaVal p q))) := by
      intro v
      rw [cccArrayA_apply, cccArrayA_apply, omegaRoot_zpow_sub_eq, hsplit_eq v,
        Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    simp_rw [hterm_eq]
    exact sum_rootOfUnity_div_shift_zero (hq j₀) hq2 (dvd_lambdaVal_right p q j₀) hlam
      (baseInt : ZMod (lambdaVal p q)) hδ _
      ((innerColCoord q n hq μ.1 j₀ pos₀).val : ZMod (q j₀))
      (fun v ↦ by
        simp only [act, innerColCoord_setColDigit_self, finAddMod_zmod])

end PathOrbitSums

end Papers.arxiv_2301_02400
