module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.EvenDegrees
public import Papers.arxiv_2312_04454.OddCaseA
public import Papers.arxiv_2312_04454.OddTailKronecker

/-!
# Odd-Degree Reciprocal Littlewood Polynomials and Main Theorem (Section 6 & Theorem 1)

Formalization of the odd-degree limit `Z_{\mathcal{L}}(2N + 1) \to \infty`
(`eventually_lt_minReciprocalLittlewoodZeros_odd` / `tendsto_minReciprocalLittlewoodZeros_odd`,
`main.tex:408-591`) and the main theorem `Z_{\mathcal{L}}(N) \to \infty`
(`maintheorem` / `tendsto_minReciprocalLittlewoodZeros`, `main.tex:116-119`) from Benjamin Bedert,
*"On the zeros of reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`), proved under standard
Lean axioms and `Fourier.sahasrabudhe_boundedComplexity`.

## Main declarations

- `eventually_lt_minReciprocalLittlewoodZeros_odd` / `tendsto_minReciprocalLittlewoodZeros_odd`:
  `Z_{\mathcal{L}}(2 M + 1) → ∞` (`main.tex:408-591`).
- `maintheorem` / `tendsto_minReciprocalLittlewoodZeros`: Main Theorem (`main.tex:116-119`),
  `Z_{\mathcal{L}}(N) → ∞` as `N → ∞`.

## Source correspondence

- `main.tex:116-119`: Main Theorem.
- `main.tex:408-591`: Section 6 proof of `Z_{\mathcal{L}}(2 M + 1) → ∞`.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset Filter

public section

/-- Lower bound growth for odd degrees (`main.tex:408-591`): for every `d : ℕ`, all
sufficiently large `M` satisfy `(d : ℕ∞) < minReciprocalLittlewoodZeros (2 * M + 1)`. -/
theorem eventually_lt_minReciprocalLittlewoodZeros_odd (d : ℕ) :
    ∀ᶠ M in Filter.atTop, (d : ℕ∞) < minReciprocalLittlewoodZeros (2 * M + 1) := by
  classical
  by_contra hnot
  let S_M : Set ℕ := {M : ℕ | 1 ≤ M ∧ minReciprocalLittlewoodZeros (2 * M + 1) ≤ (d : ℕ∞)}
  have hSM_inf : S_M.Infinite := infinite_le_of_not_eventually_lt hnot
  let S : Set ℕ := (fun M : ℕ ↦ 2 * M + 1) '' S_M
  have hS_inf : S.Infinite := hSM_inf.image (fun _ _ _ _ h ↦ by omega)
  have hS_odd : ∀ N ∈ S, Odd N ∧ 3 ≤ N := by
    rintro _ ⟨M, hM, rfl⟩; dsimp only; exact ⟨⟨M, rfl⟩, by have := hM.1; omega⟩
  have hex_P : ∀ N ∈ S, ∃ P : ℂ[X],
      IsReciprocalLittlewood N P ∧ unimodularZeroCount P ≤ (d : ℕ∞) := by
    rintro _ ⟨M, hM, rfl⟩; exact exists_le_of_sInf_le hM.2
  choose P_raw hP_rec hP_roots using hex_P
  let Q : ℕ → ℂ[X] := fun N ↦ if h : N ∈ S then oddHalfPoly ((N - 1) / 2) (P_raw N h) else 0
  let R : Finset ℤ := {-1, 0, 1}
  let d_Q : ℕ := 2 * d + 1
  have hQ_coeff : ∀ (N : ℕ) (hN : N ∈ S) (k : ℕ),
      (Q N).coeff k =
        if Odd k ∧ k ≤ N then (P_raw N hN).coeff ((N - 1) / 2 + (k + 1) / 2) else 0 :=
    fun N hN k ↦ by
      rcases hS_odd N hN with ⟨⟨M, hNM⟩, _⟩
      have hM_eq : 2 * ((N - 1) / 2) + 1 = N := by omega
      simp only [Q, hN, ↓reduceDIte, coeff_oddHalfPoly, hM_eq]
  have hQ_parity : ∀ N ∈ S, ∀ k ≤ N,
      (Odd k → (Q N).coeff k = 1 ∨ (Q N).coeff k = -1) ∧
      (Even k → (Q N).coeff k = 0) := fun N hN k hk ↦ by
    have hspec := (isReciprocalLittlewood_iff_coeff N (P_raw N hN)).mp (hP_rec N hN)
    rw [hQ_coeff N hN k]
    constructor
    · intro hodd
      simp only [hodd, hk, and_self, ↓reduceIte]
      rcases hS_odd N hN with ⟨⟨M, hNM⟩, _⟩
      rcases hodd with ⟨u, rfl⟩
      exact hspec.2.1 ((N - 1) / 2 + (2 * u + 1 + 1) / 2) (by omega)
    · intro hev; simp [Nat.not_odd_iff_even.mpr hev]
  have hQ_deg : ∀ N ∈ S, (Q N).natDegree = N := fun N hN ↦ by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · rw [natDegree_le_iff_coeff_eq_zero]; intro k hk
      rw [hQ_coeff N hN k]; simp [show ¬k ≤ N by omega]
    · rcases (hQ_parity N hN N le_rfl).1 (hS_odd N hN).1 with h1 | h1 <;> simp [h1]
  have hQ_R : ∀ N ∈ S, ∀ n ≤ N, ∃ c ∈ R, (Q N).coeff n = (c : ℂ) := fun N hN n hn ↦ by
    rcases Nat.even_or_odd n with hev | hodd
    · exact ⟨0, by simp [R], by simp [(hQ_parity N hN n hn).2 hev]⟩
    · rcases (hQ_parity N hN n hn).1 hodd with h1 | h1
      · exact ⟨1, by simp [R], by simp [h1]⟩
      · exact ⟨-1, by simp [R], by simp [h1]⟩
  have hQ_roots : ∀ N ∈ S,
      trigZeroCount (fun θ ↦ ((Q N).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) ≤ d_Q :=
    fun N hN ↦ by
      rcases hS_odd N hN with ⟨⟨M, hNM⟩, _⟩
      have hM_div : (N - 1) / 2 = M := by omega
      have hrec := hP_rec N hN
      have hspec := (isReciprocalLittlewood_iff_coeff N (P_raw N hN)).mp hrec
      have hreal : ∀ k, ((P_raw N hN).coeff k).im = 0 := fun k ↦ by
        by_cases hk : k ≤ N
        · rcases hspec.2.1 k hk with h1 | h1 <;> simp [h1]
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hspec.1]; omega), Complex.zero_im]
      have heval_eq : (fun θ : ℝ ↦ ((Q N).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) =
          (fun θ : ℝ ↦ ((oddHalfPoly M (P_raw N hN)).eval
            (Complex.exp ((θ : ℂ) * Complex.I))).re) := by
        ext θ; simp only [Q, hN, ↓reduceDIte, hM_div]
      rw [heval_eq]
      exact encard_re_oddHalfPoly_le_of_unimodularZeroCount_le (hNM ▸ hspec.1) hrec.2 hreal
        (hP_roots N hN)
  obtain ⟨D_raw, hD2, hD_sp, hDeven, hstruct⟩ := structurelem R d_Q
  subst hD_sp
  set D := structurePeriod R d_Q
  have hD1 : 1 ≤ D := by omega
  obtain ⟨S', hS'_sub, hS'_inf, l, hl1, _, ρ, hρ_mono, hρ0, hρl, εFam, hε_R, E, hε_wit, hQN,
      hE_card, hE_norm_raw⟩ :=
    hstruct S hS_inf Q (fun N hN ↦ ⟨hQ_deg N hN, hQ_R N hN, hQ_roots N hN⟩)
  have hR_sup : (R.sup fun r ↦ Int.natAbs r : ℕ) = 1 := by decide
  have hE_norm : ∀ N n, ‖(E N).coeff n‖ ≤ 2 := fun N n ↦ by
    simpa [hR_sup] using hE_norm_raw N n
  have hε_parity : ∀ (j : Fin l) (m : Fin D),
      (Odd m.val → εFam j m = 1 ∨ εFam j m = -1) ∧
      (Even m.val → εFam j m = 0) := fun j m ↦ by
    rcases hS'_inf.nonempty with ⟨N₀, hN₀⟩
    rcases hε_wit N₀ hN₀ j m with ⟨n, hnN, hmod, hcoeff⟩
    have hmod' : n % D = m.val := hmod
    rcases hDeven with ⟨M_D₀, hDM⟩
    have hdiv := Nat.div_add_mod n D
    have hDq : D * (n / D) = 2 * (M_D₀ * (n / D)) := by rw [hDM]; ring
    constructor
    · intro ⟨u, hu⟩
      have hn_odd : Odd n :=
        ⟨M_D₀ * (n / D) + u, hdiv.symm.trans (by rw [hDq, hmod', hu]; ring)⟩
      rcases (hQ_parity N₀ (hS'_sub hN₀) n hnN).1 hn_odd with h1 | h1
      · exact Or.inl (by exact_mod_cast hcoeff.symm.trans h1)
      · exact Or.inr (by exact_mod_cast hcoeff.symm.trans h1)
    · intro ⟨u, hu⟩
      have hn_ev : Even n :=
        ⟨M_D₀ * (n / D) + u, hdiv.symm.trans (by rw [hDq, hmod', hu]; ring)⟩
      have h0 := (hQ_parity N₀ (hS'_sub hN₀) n hnN).2 hn_ev
      exact_mod_cast hcoeff.symm.trans h0
  let M_D : ℕ := D / 2
  have hD_two_M : D = 2 * M_D := by rcases hDeven with ⟨u, hu⟩; dsimp [M_D]; omega
  by_cases hCaseB : (∀ j : Fin l, εFam j = εFam ⟨0, hl1⟩) ∧
      (∀ m : Fin D, εFam ⟨0, hl1⟩ m = -εFam ⟨0, hl1⟩ (oddModNeg hD1 m))
  · -- Case B: single antisymmetric odd-supported pattern `ε`
    rcases hCaseB with ⟨hε_all, hε_anti⟩
    let ε : Fin D → ℤ := εFam ⟨0, hl1⟩
    have hε_par : ∀ m : Fin D, (Odd m.val → ε m = 1 ∨ ε m = -1) ∧ (Even m.val → ε m = 0) :=
      hε_parity ⟨0, hl1⟩
    have hMD2 : 2 ≤ M_D := by
      by_contra hlt2
      have hMD_eq1 : M_D = 1 := by omega
      let m1 : Fin D := ⟨1, by omega⟩
      have hneg1 : oddModNeg hD1 m1 = m1 := Fin.ext (by
        rw [oddModNeg_val]
        have hm1 : m1.val = 1 := rfl
        rw [hm1, hD_two_M, hMD_eq1])
      have ha1 : ε m1 = -ε m1 := by have h := hε_anti m1; rwa [hneg1] at h
      rcases (hε_par m1).1 ⟨0, rfl⟩ with h1 | h1 <;> omega
    have hDZ_pos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD1
    let εZ : ℤ → ℤ := fun k ↦
      ε ⟨(k % (D : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos k hDZ_pos
        have hnn := Int.emod_nonneg k hDZ_pos.ne'
        exact_mod_cast (Int.toNat_of_nonneg hnn).symm ▸ hlt⟩
    have hεZ_nat : ∀ m : ℕ, εZ (m : ℤ) = ε ⟨m % D, Nat.mod_lt m hD1⟩ := fun _ ↦ rfl
    have hεZ_fin : ∀ m : Fin D, εZ (m.val : ℤ) = ε m := fun m ↦ by
      rw [hεZ_nat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt m.isLt)
    have hεZ_per : ∀ k : ℤ, εZ (k + (2 * M_D : ℤ)) = εZ k := fun k ↦ by
      dsimp only [εZ]; congr 1; ext; dsimp
      have h2M : k + (2 * (M_D : ℤ)) = (D : ℤ) * 1 + k := by
        have hD_evZ : (2 * (M_D : ℤ)) = (D : ℤ) := by exact_mod_cast hD_two_M.symm
        linarith
      rw [h2M, Int.mul_add_emod_self_left]
    have hεZ_symm : ∀ k : ℤ, εZ (-k) = -εZ k := fun k ↦ by
      let r_k : ℕ := (k % (D : ℤ)).toNat
      have hr_eq : (r_k : ℤ) = k % (D : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hDZ_pos.ne')
      have hr_lt : r_k < D := by exact_mod_cast hr_eq ▸ Int.emod_lt_of_pos k hDZ_pos
      have hmod_neg : (-k) % (D : ℤ) = (((D - r_k) % D : ℕ) : ℤ) := by
        by_cases hr0 : r_k = 0
        · have hdvd : (D : ℤ) ∣ k := Int.dvd_of_emod_eq_zero (by omega)
          rcases hdvd with ⟨q, rfl⟩
          simp [hr0]
        · have h1 : -k = (D : ℤ) * (-(k / (D : ℤ)) - 1) + ((D : ℤ) - (r_k : ℤ)) := by
            have hdiv := Int.mul_ediv_add_emod k (D : ℤ)
            rw [← hr_eq] at hdiv; linarith
          have hsub_lt : D - r_k < D := by omega
          rw [h1, Int.mul_add_emod_self_left, Nat.mod_eq_of_lt hsub_lt, Nat.cast_sub hr_lt.le,
            Int.emod_eq_of_lt (by omega) (by omega)]
      have hlhs : εZ (-k) = ε (oddModNeg hD1 ⟨r_k, hr_lt⟩) := by
        dsimp only [εZ]; congr 1; ext; rw [oddModNeg_val]; dsimp
        rw [hmod_neg, Int.toNat_natCast]
      have hrhs : εZ k = ε ⟨r_k, hr_lt⟩ := rfl
      rw [hlhs, hrhs]
      have ha : ε ⟨r_k, hr_lt⟩ = -ε (oddModNeg hD1 ⟨r_k, hr_lt⟩) := hε_anti ⟨r_k, hr_lt⟩
      omega
    have hεZ_odd : ∀ k : ℤ, Odd k → εZ k = 1 ∨ εZ k = -1 := fun k ⟨u, hu⟩ ↦ by
      let r_k : ℕ := (k % (D : ℤ)).toNat
      have hr_eq : (r_k : ℤ) = k % (D : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hDZ_pos.ne')
      have hr_lt : r_k < D := by exact_mod_cast hr_eq ▸ Int.emod_lt_of_pos k hDZ_pos
      have hdiv := Int.mul_ediv_add_emod k (D : ℤ)
      have hDq : (D : ℤ) * (k / (D : ℤ)) = 2 * ((M_D : ℤ) * (k / (D : ℤ))) := by
        rw [show (D : ℤ) = 2 * (M_D : ℤ) by exact_mod_cast hD_two_M]; ring
      have hr_odd : Odd r_k := by
        by_contra hnot_odd
        rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨v, hv⟩
        have hr_evZ : (r_k : ℤ) = (v : ℤ) + (v : ℤ) := by exact_mod_cast hv
        omega
      exact (hε_par ⟨r_k, hr_lt⟩).1 hr_odd
    have hεZ_even : ∀ k : ℤ, Even k → εZ k = 0 := fun k ⟨u, hu⟩ ↦ by
      let r_k : ℕ := (k % (D : ℤ)).toNat
      have hr_eq : (r_k : ℤ) = k % (D : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hDZ_pos.ne')
      have hr_lt : r_k < D := by exact_mod_cast hr_eq ▸ Int.emod_lt_of_pos k hDZ_pos
      have hdiv := Int.mul_ediv_add_emod k (D : ℤ)
      have hDq : (D : ℤ) * (k / (D : ℤ)) = 2 * ((M_D : ℤ) * (k / (D : ℤ))) := by
        rw [show (D : ℤ) = 2 * (M_D : ℤ) by exact_mod_cast hD_two_M]; ring
      have hr_ev : Even r_k := by
        by_contra hnot_ev
        rcases Nat.not_even_iff_odd.mp hnot_ev with ⟨v, hv⟩
        have hr_odZ : (r_k : ℤ) = 2 * (v : ℤ) + 1 := by exact_mod_cast hv
        omega
      exact (hε_par ⟨r_k, hr_lt⟩).2 hr_ev
    obtain ⟨S'', hS''_sub, hS''_inf, L', _, τ, hτ_mem, _, δ, a_raw, b_raw, ha_lim, hb_lim, hcor⟩ :=
      coroflem1 R d_Q S' hS'_inf Q (fun N hN ↦ ⟨hQ_deg N (hS'_sub hN), hQ_R N (hS'_sub hN),
        hQ_roots N (hS'_sub hN)⟩) hρ_mono hρ0 hρl hε_all hQN hE_card
    have hS''_S : S'' ⊆ S := hS''_sub.trans hS'_sub
    have hδ_vals : ∀ (j : Fin L') (m : Fin D),
        (Even m.val → δ j m = 0) ∧ (Odd m.val → δ j m = 0 ∨ δ j m = -2 * ε m) := fun j m ↦ by
      rcases hS''_inf.nonempty with ⟨N₀, hN₀⟩
      rcases (hcor N₀ hN₀).2.2.2.2.1 j m with ⟨n, hnN, hmod, hqc⟩
      have hmod' : n % D = m.val := hmod
      have hdiv := Nat.div_add_mod n D
      have hDq : D * (n / D) = 2 * (M_D * (n / D)) := by rw [hD_two_M]; ring
      constructor
      · intro ⟨u, hu⟩
        have hn_ev : Even n :=
          ⟨M_D * (n / D) + u, hdiv.symm.trans (by rw [hDq, hmod', hu]; ring)⟩
        have hq0 := (hQ_parity N₀ (hS''_S hN₀) n hnN).2 hn_ev
        have he0 := (hε_par m).2 ⟨u, hu⟩
        have hsum0 : ε m + δ j m = 0 := by exact_mod_cast hqc.symm.trans hq0
        omega
      · intro ⟨u, hu⟩
        have hn_od : Odd n :=
          ⟨M_D * (n / D) + u, hdiv.symm.trans (by rw [hDq, hmod', hu]; ring)⟩
        rcases (hQ_parity N₀ (hS''_S hN₀) n hnN).1 hn_od with hq1 | hq1
        · have hs : ε m + δ j m = 1 := by exact_mod_cast hqc.symm.trans hq1
          rcases (hε_par m).1 ⟨u, hu⟩ with he1 | he1 <;> omega
        · have hs : ε m + δ j m = -1 := by exact_mod_cast hqc.symm.trans hq1
          rcases (hε_par m).1 ⟨u, hu⟩ with he1 | he1 <;> omega
    rcases exists_infinite_subset_const (F := Finset.univ) hS''_inf
        (f := fun N : ℕ ↦ (⟨(N + 1) % D, Nat.mod_lt _ hD1⟩ : Fin D))
        (fun _ _ ↦ Finset.mem_univ _) with
      ⟨rTop_fin, _, S₃, hS₃_sub, hS₃_inf, hrTop_eq⟩
    let rTop : ℕ := rTop_fin.val
    have hrTop_lt : rTop < 2 * M_D := hD_two_M ▸ rTop_fin.isLt
    have hrTop_even : Even rTop := by
      rcases hS₃_inf.nonempty with ⟨N₀, hN₀⟩
      rcases (hS_odd N₀ (hS''_S (hS₃_sub hN₀))).1 with ⟨M₀, hNM₀⟩
      have hmod_eq : (N₀ + 1) % D = rTop := congrArg Fin.val (hrTop_eq N₀ hN₀)
      have hdiv := Nat.div_add_mod (N₀ + 1) D
      have hDq : D * ((N₀ + 1) / D) = 2 * (M_D * ((N₀ + 1) / D)) := by
        rw [hD_two_M]; ring
      by_contra hnot_ev; rcases Nat.not_even_iff_odd.mp hnot_ev with ⟨v, hv⟩; omega
    let K_N : ℕ → ℕ := fun N ↦ ((N + 1) / D) * D
    have hKN_eq : ∀ N ∈ S₃, K_N N + rTop = N + 1 := fun N hN ↦ by
      dsimp only [K_N]
      have hmod_eq : (N + 1) % D = rTop := congrArg Fin.val (hrTop_eq N hN)
      have hdiv := Nat.div_add_mod (N + 1) D
      rw [mul_comm ((N + 1) / D) D, ← hmod_eq]; exact hdiv
    let tail_raw : ℕ → Fin rTop → ℤ := fun N m ↦
      if Odd m.val then (if 0 < ((Q N).coeff (K_N N + m.val)).re then 1 else -1) else 0
    let F_tail : Finset (Fin rTop → ℤ) := Fintype.piFinset fun _ ↦ ({-1, 0, 1} : Finset ℤ)
    have htail_mem : ∀ N ∈ S₃, tail_raw N ∈ F_tail := fun N _ ↦ by
      rw [Fintype.mem_piFinset]; intro m; dsimp only [tail_raw]; split_ifs <;> simp
    rcases exists_infinite_subset_const hS₃_inf htail_mem with
      ⟨tail₀, htail₀_F, S₃', hS₃'_sub, hS₃'_inf, htail_const⟩
    let tail : ℕ → ℤ := fun m ↦ if hm : m < rTop then tail₀ ⟨m, hm⟩ else 0
    have htail_in_R : ∀ m : Fin rTop, tail m.val ∈ ({-1, 0, 1} : Finset ℤ) := fun m ↦ by
      simp only [tail, m.isLt, ↓reduceDIte]; exact Fintype.mem_piFinset.mp htail₀_F m
    have htail_coeff : ∀ N ∈ S₃', ∀ m < rTop,
        (Q N).coeff (K_N N + m) = (tail m : ℂ) := fun N hN m hm ↦ by
      have hNS : N ∈ S := hS''_S (hS₃_sub (hS₃'_sub hN))
      have hle_N : K_N N + m ≤ N := by have := hKN_eq N (hS₃'_sub hN); omega
      have hKN_ev : Even (K_N N) := ⟨((N + 1) / D) * M_D, by dsimp [K_N]; rw [hD_two_M]; ring⟩
      have ht_eq : tail m = tail_raw N ⟨m, hm⟩ := by
        simp only [tail, hm, ↓reduceDIte, htail_const N hN]
      rw [ht_eq]; dsimp only [tail_raw]
      rcases Nat.even_or_odd m with ⟨u, hu⟩ | ⟨u, hu⟩
      · simp only [Nat.not_odd_iff_even.mpr ⟨u, hu⟩, ↓reduceIte, Int.cast_zero]
        rcases hKN_ev with ⟨v, hv⟩
        exact (hQ_parity N hNS (K_N N + m) hle_N).2 ⟨v + u, by omega⟩
      · simp only [show Odd m from ⟨u, hu⟩, ↓reduceIte]
        rcases hKN_ev with ⟨v, hv⟩
        rcases (hQ_parity N hNS (K_N N + m) hle_N).1 ⟨v + u, by omega⟩ with h1 | h1 <;>
          (rw [h1]; norm_num)
    have htail_spec : ∀ m < rTop,
        (Odd m → tail m = εZ (m : ℤ) ∨ tail m = -εZ (m : ℤ)) ∧
        (Even m → tail m = 0) := fun m hm ↦ by
      rcases hS₃'_inf.nonempty with ⟨N₀, hN₀⟩
      have hNS : N₀ ∈ S := hS''_S (hS₃_sub (hS₃'_sub hN₀))
      have hle_N : K_N N₀ + m ≤ N₀ := by have := hKN_eq N₀ (hS₃'_sub hN₀); omega
      have hKN_ev : Even (K_N N₀) := ⟨((N₀ + 1) / D) * M_D, by dsimp [K_N]; rw [hD_two_M]; ring⟩
      have hc := htail_coeff N₀ hN₀ m hm
      constructor
      · intro ⟨u, hu⟩
        rcases hKN_ev with ⟨v, hv⟩
        have hpm_t : tail m = 1 ∨ tail m = -1 := by
          rcases (hQ_parity N₀ hNS _ hle_N).1 ⟨v + u, by omega⟩ with h1 | h1
          · exact Or.inl (Int.cast_inj.mp (hc.symm.trans (by simpa using h1)))
          · exact Or.inr (Int.cast_inj.mp (hc.symm.trans (by simpa using h1)))
        rcases hpm_t with ht1 | ht1 <;>
          rcases hεZ_odd (m : ℤ) ⟨u, by exact_mod_cast hu⟩ with he1 | he1 <;> omega
      · intro ⟨u, hu⟩
        rcases hKN_ev with ⟨v, hv⟩
        have h0 := (hQ_parity N₀ hNS _ hle_N).2 ⟨v + u, by omega⟩
        exact Int.cast_inj.mp (hc.symm.trans (by simpa using h0))
    have hKN_lim : Filter.Tendsto (fun N : ℕ ↦ (K_N N : ℝ) / (N : ℝ))
        (Filter.atTop ⊓ Filter.principal S₃') (nhds 1) := by
      have h1 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) + ((1 : ℝ) - (rTop : ℝ)) / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal S₃') (nhds (1 + 0)) :=
        tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop :
            Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop)
          ).mono_left inf_le_left)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h),
        Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)] with N hN hN1
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkR : (K_N N : ℝ) = (N : ℝ) + 1 - (rTop : ℝ) := by
        have hcast : (K_N N : ℝ) + (rTop : ℝ) = (N : ℝ) + 1 := by
          exact_mod_cast hKN_eq N (hS₃'_sub hN)
        linarith
      rw [hkR]; field_simp [hNne]; ring
    let S₄ : Set ℕ := S₃'
    have hS₄_inf : S₄.Infinite := hS₃'_inf
    have hS₄_S'' : S₄ ⊆ S'' := hS₃'_sub.trans hS₃_sub
    let a' : ℕ → Fin L' → ℕ := fun N j ↦ min (a_raw N j) (K_N N)
    let b' : ℕ → Fin L' → ℕ := fun N j ↦ min (b_raw N j) (K_N N)
    have hab'_dvd : ∀ N ∈ S₄, ∀ j : Fin L',
        a' N j ≤ b' N j ∧ b' N j ≤ K_N N ∧ D ∣ a' N j ∧ D ∣ b' N j := fun N hN j ↦ by
      have hc := hcor N (hS₄_S'' hN)
      have hab_lt := (hc.1 j).1
      have hdvd_a := (hc.2.2.2.1 j).1
      have hdvd_b := (hc.2.2.2.1 j).2
      have hdvd_K : D ∣ K_N N := dvd_mul_left D _
      refine ⟨min_le_min_right _ hab_lt.le, min_le_right _ _, ?_, ?_⟩
      · by_cases hle : a_raw N j ≤ K_N N
        · simpa [a', min_eq_left hle] using hdvd_a
        · simpa [a', min_eq_right (le_of_not_ge hle)] using hdvd_K
      · by_cases hle : b_raw N j ≤ K_N N
        · by_cases hltN1 : b_raw N j < N + 1
          · simpa [b', min_eq_left hle] using hdvd_b hltN1
          · have heqN1 : K_N N = N + 1 := by
              have := (hc.1 j).2; have := hKN_eq N (hS₃'_sub hN); omega
            have heqb : b_raw N j = K_N N := by have := (hc.1 j).2; omega
            simpa [b', heqb] using hdvd_K
        · simpa [b', min_eq_right (le_of_not_ge hle)] using hdvd_K
    have ha'_lim : ∀ j : Fin L', Filter.Tendsto (fun N : ℕ ↦ (a' N j : ℝ) / (N : ℝ))
        (Filter.atTop ⊓ Filter.principal S₄) (nhds (τ j)) := fun j ↦ by
      have ha_sub := (ha_lim j).mono_left (inf_le_inf_left _ (Filter.principal_mono.mpr hS₄_S''))
      have hm := ha_sub.min hKN_lim
      rw [min_eq_left (hτ_mem j).2] at hm
      exact hm.congr' (Filter.Eventually.of_forall fun N ↦ by
        dsimp only [a']; rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg N)])
    have hb'_lim : ∀ j : Fin L', Filter.Tendsto (fun N : ℕ ↦ (b' N j : ℝ) / (N : ℝ))
        (Filter.atTop ⊓ Filter.principal S₄) (nhds (τ j)) := fun j ↦ by
      have hb_sub := (hb_lim j).mono_left (inf_le_inf_left _ (Filter.principal_mono.mpr hS₄_S''))
      have hm := hb_sub.min hKN_lim
      rw [min_eq_left (hτ_mem j).2] at hm
      exact hm.congr' (Filter.Eventually.of_forall fun N ↦ by
        dsimp only [b']; rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg N)])
    let P_set : Finset ℝ := insert 0 (insert 1 (Finset.univ.image τ))
    have h0P : (0 : ℝ) ∈ P_set := Finset.mem_insert_self 0 _
    have h1P : (1 : ℝ) ∈ P_set := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
    have hP_card2 : 2 ≤ P_set.card := (show 2 = ({0, 1} : Finset ℝ).card by simp).trans_le
      (Finset.card_le_card fun x hx ↦ (Finset.mem_insert.mp hx).elim
        (fun h ↦ h ▸ h0P) (fun h ↦ Finset.mem_singleton.mp h ▸ h1P))
    let l_τ : ℕ := P_set.card - 1
    have hl_τ1 : 1 ≤ l_τ := by omega
    have hP_card_eq : P_set.card = l_τ + 1 := by omega
    let ρ_τ : Fin (l_τ + 1) → ℝ := fun idx ↦ P_set.orderEmbOfFin hP_card_eq idx
    have hρ_τ_mono : StrictMono ρ_τ := (P_set.orderEmbOfFin hP_card_eq).strictMono
    have hP_bounds : ∀ x ∈ P_set, 0 ≤ x ∧ x ≤ 1 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ⟨le_rfl, zero_le_one⟩
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact ⟨zero_le_one, le_rfl⟩
        · rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩; exact hτ_mem j
    have hρ_τ0 : ρ_τ 0 = 0 := by
      change P_set.orderEmbOfFin hP_card_eq ⟨0, Nat.succ_pos l_τ⟩ = 0
      rw [Finset.orderEmbOfFin_zero hP_card_eq (Nat.succ_pos l_τ)]
      exact le_antisymm (Finset.min'_le P_set 0 h0P)
        (Finset.le_min' P_set _ _ fun x hx ↦ (hP_bounds x hx).1)
    let jₗ : Fin (l_τ + 1) := ⟨l_τ, Nat.lt_succ_self l_τ⟩
    have hρ_τl : ρ_τ jₗ = 1 := by
      change P_set.orderEmbOfFin hP_card_eq ⟨l_τ + 1 - 1, Nat.sub_lt (Nat.succ_pos l_τ)
        Nat.zero_lt_one⟩ = 1
      rw [Finset.orderEmbOfFin_last hP_card_eq (Nat.succ_pos l_τ)]
      exact le_antisymm (Finset.max'_le P_set _ _ fun x hx ↦ (hP_bounds x hx).2)
        (Finset.le_max' P_set 1 h1P)
    have hjₗ_ne0 : jₗ ≠ 0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [jₗ] at hv; omega
    have hex_j_rep : ∀ idx : Fin (l_τ + 1), 0 < idx.val → idx.val < l_τ →
        ∃ j : Fin L', τ j = ρ_τ idx := fun idx hpos hlt ↦ by
      have hmem : ρ_τ idx ∈ P_set := P_set.orderEmbOfFin_mem hP_card_eq idx
      have hne0 : ρ_τ idx ≠ 0 := by
        rw [← hρ_τ0]
        exact (hρ_τ_mono (Fin.pos_iff_ne_zero.mpr (by
          intro h; rw [h] at hpos; exact lt_irrefl 0 hpos))).ne'
      have hne1 : ρ_τ idx ≠ 1 := by
        rw [← hρ_τl]
        exact (hρ_τ_mono (Fin.lt_def.mpr (show idx.val < jₗ.val from hlt))).ne
      rcases Finset.mem_insert.mp hmem with h0 | h1
      · exact absurd h0 hne0
      · rcases Finset.mem_insert.mp h1 with h1' | himg
        · exact absurd h1' hne1
        · rcases Finset.mem_image.mp himg with ⟨j, _, hj⟩; exact ⟨j, hj⟩
    let r_int : ℕ → Fin (l_τ + 1) → ℕ := fun N idx ↦
      if h0 : idx.val = 0 then 0
      else if hl : idx.val < l_τ then a' N (hex_j_rep idx (Nat.pos_of_ne_zero h0) hl).choose
      else K_N N
    have hr_int0 : ∀ N, r_int N 0 = 0 := fun _ ↦ rfl
    have hr_int_last : ∀ N, r_int N jₗ = K_N N := fun N ↦ by
      dsimp only [r_int, jₗ]; simp [show l_τ ≠ 0 by omega]
    have hr_int_lim : ∀ idx : Fin (l_τ + 1),
        Filter.Tendsto (fun N : ℕ ↦ (r_int N idx : ℝ) / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal S₄) (nhds (ρ_τ idx)) := fun idx ↦ by
      by_cases h0 : idx.val = 0
      · have hidx0 : idx = 0 := Fin.ext h0; subst hidx0
        simp only [hr_int0, Nat.cast_zero, zero_div, hρ_τ0]; exact tendsto_const_nhds
      · by_cases hlt : idx.val < l_τ
        · let j_rep := (hex_j_rep idx (Nat.pos_of_ne_zero h0) hlt).choose
          have hj_rep : τ j_rep = ρ_τ idx := (hex_j_rep idx (Nat.pos_of_ne_zero h0) hlt).choose_spec
          have heq : ∀ N, r_int N idx = a' N j_rep := fun N ↦ by
            dsimp only [r_int]; simp [h0, hlt, j_rep]
          simp_rw [heq]
          have hlim := ha'_lim j_rep
          rwa [hj_rep] at hlim
        · have hidxl : idx = jₗ := Fin.ext (by have := idx.isLt; dsimp [jₗ]; omega)
          subst hidxl; simp_rw [hr_int_last]; rw [hρ_τl]; exact hKN_lim
    let ι_term := Fin D ⊕ (Fin rTop ⊕ Fin rTop) ⊕ ((Fin L' × Fin D) ⊕ (Fin L' × Fin D))
    let K_max : ℕ := Fintype.card ι_term
    let e_ι : Fin K_max ≃ ι_term := (Fintype.equivFin ι_term).symm
    let coeff_ι : Fin (l_τ + 1) → ι_term → ℤ
      | idx, Sum.inl m => if idx = 0 then -ε m else if idx = jₗ then ε m else 0
      | idx, Sum.inr (Sum.inl (Sum.inl m)) => if idx = jₗ then tail m.val else 0
      | idx, Sum.inr (Sum.inl (Sum.inr m)) => if idx = jₗ then -tail m.val else 0
      | idx, Sum.inr (Sum.inr (Sum.inl p)) => if τ p.1 = ρ_τ idx then δ p.1 p.2 else 0
      | idx, Sum.inr (Sum.inr (Sum.inr p)) => if τ p.1 = ρ_τ idx then -δ p.1 p.2 else 0
    let freq_ι : ℕ → Fin (l_τ + 1) → ι_term → ℤ
      | _, _, Sum.inl m => (m.val : ℤ) - (M_D : ℤ)
      | _, _, Sum.inr (Sum.inl (Sum.inl m)) => (m.val : ℤ) + (M_D : ℤ)
      | _, _, Sum.inr (Sum.inl (Sum.inr m)) => (m.val : ℤ) - (M_D : ℤ)
      | N, idx, Sum.inr (Sum.inr (Sum.inl p)) =>
          if τ p.1 = ρ_τ idx then
            ((b' N p.1 : ℤ) - (r_int N idx : ℤ)) + ((p.2.val : ℤ) - (M_D : ℤ))
          else 0
      | N, idx, Sum.inr (Sum.inr (Sum.inr p)) =>
          if τ p.1 = ρ_τ idx then
            ((a' N p.1 : ℤ) - (r_int N idx : ℤ)) + ((p.2.val : ℤ) - (M_D : ℤ))
          else 0
    let coeff_nat : Fin (l_τ + 1) → ℕ → ℤ := fun idx k ↦
      if hk : k < K_max then coeff_ι idx (e_ι ⟨k, hk⟩) else 0
    let freq_nat : ℕ → Fin (l_τ + 1) → ℕ → ℤ := fun N idx k ↦
      if hk : k < K_max then freq_ι N idx (e_ι ⟨k, hk⟩) else 0
    let B_grp : ℕ → Fin (l_τ + 1) → ℝ → ℂ := fun N idx θ ↦
      ∑ k ∈ Finset.range K_max, (coeff_nat idx k : ℂ) * eUnit ((freq_nat N idx k : ℝ) * θ)
    have hB_grp_ι : ∀ N idx θ, B_grp N idx θ =
        ∑ x : ι_term, (coeff_ι idx x : ℂ) * eUnit ((freq_ι N idx x : ℝ) * θ) := fun N idx θ ↦ by
      dsimp only [B_grp]
      rw [← Fin.sum_univ_eq_sum_range]
      have hfin : (∑ k : Fin K_max, (coeff_nat idx k.val : ℂ) *
            eUnit ((freq_nat N idx k.val : ℝ) * θ)) =
          ∑ k : Fin K_max, (coeff_ι idx (e_ι k) : ℂ) * eUnit ((freq_ι N idx (e_ι k) : ℝ) * θ) :=
        Finset.sum_congr rfl fun k _ ↦ by simp [coeff_nat, freq_nat, k.isLt]
      rw [hfin]
      exact e_ι.sum_comp (fun x ↦ (coeff_ι idx x : ℂ) * eUnit ((freq_ι N idx x : ℝ) * θ))
    let A₀ : ℝ → ℂ := fun θ ↦
      ∑ m ∈ Finset.range (2 * M_D), (εZ (m : ℤ) : ℂ) * eUnit (((m : ℤ) - (M_D : ℤ) : ℤ) * θ)
    let dFn : ℝ → ℂ := fun θ ↦ eUnit ((M_D : ℝ) * θ) - eUnit (-(M_D : ℝ) * θ)
    let Δ_fn : Fin L' → ℝ → ℂ := fun j θ ↦
      ∑ m : Fin D, (δ j m : ℂ) * eUnit (((m.val : ℤ) - (M_D : ℤ) : ℤ) * θ)
    have hA₀_fin : ∀ θ : ℝ, A₀ θ =
        ∑ m : Fin D, (ε m : ℂ) * eUnit (((m.val : ℤ) - (M_D : ℤ) : ℤ) * θ) := fun θ ↦ by
      dsimp only [A₀]; rw [← hD_two_M, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hεZ_fin m]
    have hB_grp_formula : ∀ N idx θ, B_grp N idx θ =
        (if idx = 0 then -A₀ θ else if idx = jₗ then A₀ θ else 0) +
        (if idx = jₗ then dFn θ * ∑ m ∈ Finset.range rTop,
          (tail m : ℂ) * eUnit ((m : ℝ) * θ) else 0) +
        ∑ j : Fin L', if τ j = ρ_τ idx then
          Δ_fn j θ * (eUnit ((((b' N j : ℤ) - (r_int N idx : ℤ) : ℤ) : ℝ) * θ) -
            eUnit ((((a' N j : ℤ) - (r_int N idx : ℤ) : ℤ) : ℝ) * θ))
        else 0 := fun N idx θ ↦ by
      rw [hB_grp_ι N idx θ]; dsimp only [ι_term]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hpart1 : (∑ m : Fin D, (coeff_ι idx (Sum.inl m) : ℂ) *
            eUnit ((freq_ι N idx (Sum.inl m) : ℝ) * θ)) =
          if idx = 0 then -A₀ θ else if idx = jₗ then A₀ θ else 0 := by
        rw [hA₀_fin θ]; split_ifs with h0 hl_eq
        · rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [coeff_ι, freq_ι]; simp [h0]
        · exact Finset.sum_congr rfl fun m _ ↦ by
            dsimp only [coeff_ι, freq_ι]; simp [hl_eq, hjₗ_ne0]
        · exact Finset.sum_eq_zero fun m _ ↦ by dsimp only [coeff_ι]; simp [h0, hl_eq]
      have hpart2 : (∑ m : Fin rTop, (coeff_ι idx (Sum.inr (Sum.inl (Sum.inl m))) : ℂ) *
              eUnit ((freq_ι N idx (Sum.inr (Sum.inl (Sum.inl m))) : ℝ) * θ)) +
            (∑ m : Fin rTop, (coeff_ι idx (Sum.inr (Sum.inl (Sum.inr m))) : ℂ) *
              eUnit ((freq_ι N idx (Sum.inr (Sum.inl (Sum.inr m))) : ℝ) * θ)) =
          if idx = jₗ then dFn θ * ∑ m ∈ Finset.range rTop,
            (tail m : ℂ) * eUnit ((m : ℝ) * θ) else 0 := by
        split_ifs with hl_eq
        · dsimp only [dFn]
          rw [← Fin.sum_univ_eq_sum_range, sub_mul, Finset.mul_sum, Finset.mul_sum,
            sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp only [coeff_ι, freq_ι, hl_eq, ↓reduceIte]
            rw [mul_left_comm, ← eUnit_add]; congr 2; push_cast; ring
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp only [coeff_ι, freq_ι, hl_eq, ↓reduceIte, Int.cast_neg, neg_mul]
            congr 1; rw [mul_left_comm, ← eUnit_add]; congr 2; push_cast; ring
        · rw [Finset.sum_eq_zero (fun m _ ↦ by simp [coeff_ι, hl_eq]),
            Finset.sum_eq_zero (fun m _ ↦ by simp [coeff_ι, hl_eq]), add_zero]
      have hpart3 : (∑ j : Fin L', ∑ m : Fin D,
              (coeff_ι idx (Sum.inr (Sum.inr (Sum.inl (j, m)))) : ℂ) *
                eUnit ((freq_ι N idx (Sum.inr (Sum.inr (Sum.inl (j, m)))) : ℝ) * θ)) +
            (∑ j : Fin L', ∑ m : Fin D,
              (coeff_ι idx (Sum.inr (Sum.inr (Sum.inr (j, m)))) : ℂ) *
                eUnit ((freq_ι N idx (Sum.inr (Sum.inr (Sum.inr (j, m)))) : ℝ) * θ)) =
          ∑ j : Fin L', if τ j = ρ_τ idx then
            Δ_fn j θ * (eUnit ((((b' N j : ℤ) - (r_int N idx : ℤ) : ℤ) : ℝ) * θ) -
              eUnit ((((a' N j : ℤ) - (r_int N idx : ℤ) : ℤ) : ℝ) * θ))
          else 0 := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hτ_eq : τ j = ρ_τ idx
        · dsimp only [coeff_ι, freq_ι, Δ_fn]
          simp only [hτ_eq, ↓reduceIte]
          rw [mul_sub, Finset.sum_mul, Finset.sum_mul, sub_eq_add_neg (∑ i, _),
            ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [mul_assoc, ← eUnit_add]; congr 2; push_cast; ring
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Int.cast_neg, neg_mul, mul_assoc, ← eUnit_add]
            congr 1; congr 1; congr 1; push_cast; ring
        · dsimp only [coeff_ι]; simp [hτ_eq]
      rw [hpart1, hpart2, hpart3, add_assoc]
    have hdFn_sin : ∀ θ : ℝ, dFn θ =
        2 * Complex.I * (Real.sin (Real.pi * (D : ℝ) * θ) : ℂ) := fun θ ↦ by
      have he := eUnit_D_sub_one_eq D θ
      have hMD_half : (D : ℝ) / 2 = (M_D : ℝ) := by rw [hD_two_M]; push_cast; ring
      rw [hMD_half] at he
      calc dFn θ = eUnit (-(M_D : ℝ) * θ) * (eUnit ((D : ℝ) * θ) - 1) := by
            dsimp only [dFn]; rw [mul_sub, mul_one, ← eUnit_add]
            congr 2; rw [hD_two_M]; push_cast; ring
        _ = (eUnit (-(M_D : ℝ) * θ) * eUnit ((M_D : ℝ) * θ)) *
              (2 * Complex.I * (Real.sin (Real.pi * (D : ℝ) * θ) : ℂ)) := by rw [he]; ring
        _ = _ := by rw [← eUnit_add]; simp
    have hdFn_fac : ∀ θ : ℝ, dFn θ = eUnit (-(M_D : ℝ) * θ) * (eUnit ((D : ℝ) * θ) - 1) :=
      fun θ ↦ by
        dsimp only [dFn]; rw [mul_sub, mul_one, ← eUnit_add]
        congr 2; rw [hD_two_M]; push_cast; ring
    have htele_j : ∀ N ∈ S₄, ∀ j : Fin L', ∀ θ : ℝ,
        dFn θ * ∑ n ∈ Finset.Ico (a' N j) (b' N j),
          (δ j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ) =
        Δ_fn j θ * (eUnit ((b' N j : ℝ) * θ) - eUnit ((a' N j : ℝ) * θ)) := fun N hN j θ ↦ by
      rcases hab'_dvd N hN j with ⟨_, _, ⟨ka, hka⟩, ⟨kb, hkb⟩⟩
      have hka_le_kb : ka ≤ kb := Nat.le_of_mul_le_mul_left (by rwa [← hka, ← hkb]) hD1
      have hIco_eq : Finset.Ico (a' N j) (b' N j) = Finset.Ico (ka * D) (kb * D) := by
        rw [hka, hkb, mul_comm D ka, mul_comm D kb]
      rw [hdFn_fac θ, mul_assoc, hIco_eq,
        mul_eUnit_D_sub_one_geom_block D hD1 (δ j) θ ka kb hka_le_kb]
      have haR : ((ka * D : ℕ) : ℝ) = (a' N j : ℝ) := by rw [hka, mul_comm]
      have hbR : ((kb * D : ℕ) : ℝ) = (b' N j : ℝ) := by rw [hkb, mul_comm]
      rw [haR, hbR, ← mul_assoc]; congr 1
      dsimp only [Δ_fn]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_left_comm, ← eUnit_add]; congr 2; push_cast; ring
    have hdFn_Q_eq : ∀ N ∈ S₄, ∀ θ : ℝ,
        ∑ idx : Fin (l_τ + 1), B_grp N idx θ * eUnit ((r_int N idx : ℝ) * θ) =
          dFn θ * (Q N).eval (eUnit θ) := fun N hN θ ↦ by
      have hQ_split : (Q N).eval (eUnit θ) =
          (∑ n ∈ Finset.Ico 0 (K_N N),
            (ε ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ)) +
          (∑ j : Fin L', ∑ n ∈ Finset.Ico (a' N j) (b' N j),
            (δ j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ)) +
          ∑ m ∈ Finset.range rTop, (tail m : ℂ) * eUnit (((K_N N + m : ℕ) : ℝ) * θ) := by
        have hKN_N1 := hKN_eq N (hS₃'_sub hN)
        have hcN := hcor N (hS₄_S'' hN)
        rw [eval_eq_sum_range, hQ_deg N (hS''_S (hS₄_S'' hN))]
        have hrng : Finset.range (N + 1) = Finset.Ico 0 (K_N N) ∪ Finset.Ico (K_N N) (N + 1) := by
          ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj_top : Disjoint (Finset.Ico 0 (K_N N)) (Finset.Ico (K_N N) (N + 1)) := by
          rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
        have hpow_e : ∀ n : ℕ, (eUnit θ) ^ n = eUnit ((n : ℝ) * θ) := fun n ↦ by
          rw [eUnit_apply, ← Complex.exp_nat_mul, eUnit_apply]; congr 1; push_cast; ring
        simp_rw [hpow_e]; rw [hrng, Finset.sum_union hdisj_top]
        have htail_part : ∑ n ∈ Finset.Ico (K_N N) (N + 1),
              (Q N).coeff n * eUnit ((n : ℝ) * θ) =
            ∑ m ∈ Finset.range rTop, (tail m : ℂ) * eUnit (((K_N N + m : ℕ) : ℝ) * θ) := by
          refine Finset.sum_bij (fun n _ ↦ n - K_N N)
            (fun n hn ↦ by rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega)
            (fun n₁ hn₁ n₂ hn₂ heq ↦ by rw [Finset.mem_Ico] at hn₁ hn₂; omega)
            (fun m hm ↦ ⟨K_N N + m, Finset.mem_Ico.mpr ⟨by omega, by
              rw [Finset.mem_range] at hm; omega⟩, by omega⟩)
            (fun n hn ↦ by
              rw [Finset.mem_Ico] at hn
              have hadd : K_N N + (n - K_N N) = n := by omega
              have hc_eq : (Q N).coeff n = (tail (n - K_N N) : ℂ) := by
                conv_lhs => rw [← hadd]
                exact htail_coeff N hN (n - K_N N) (by omega)
              rw [hc_eq, hadd])
        have hbulk_part : ∑ n ∈ Finset.Ico 0 (K_N N), (Q N).coeff n * eUnit ((n : ℝ) * θ) =
            (∑ n ∈ Finset.Ico 0 (K_N N),
              (ε ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ)) +
            ∑ j : Fin L', ∑ n ∈ Finset.Ico (a' N j) (b' N j),
              (δ j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ) := by
          have hcoeff_below : ∀ n ∈ Finset.Ico 0 (K_N N),
              (Q N).coeff n = (ε ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) +
                ∑ j : Fin L', if n ∈ Finset.Ico (a' N j) (b' N j) then
                  (δ j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) else 0 := fun n hn ↦ by
            rw [Finset.mem_Ico] at hn
            have hqc := congrArg (fun P : ℂ[X] ↦ P.coeff n) hcN.2.2.2.2.2
            rw [coeff_add, coeff_sum_C_X_pow, finsetSum_coeff] at hqc
            simp_rw [coeff_sum_C_X_pow] at hqc
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)] at hqc
            rw [hqc]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hmem_iff : n ∈ Finset.Ico (a_raw N j) (b_raw N j) ↔
                n ∈ Finset.Ico (a' N j) (b' N j) := by
              simp only [Finset.mem_Ico, a', b', min_le_iff, lt_min_iff]
              exact ⟨fun ⟨ha, hb⟩ ↦ ⟨Or.inl ha, hb, hn.2⟩,
                fun ⟨ha, hb, _⟩ ↦ ⟨ha.elim id (fun h ↦ absurd hn.2 (not_lt_of_ge h)), hb⟩⟩
            exact if_congr hmem_iff rfl rfl
          rw [Finset.sum_congr rfl (fun n hn ↦ by rw [hcoeff_below n hn, add_mul]),
            Finset.sum_add_distrib]
          congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
          have hfil : (Finset.Ico 0 (K_N N)).filter (fun n ↦ n ∈ Finset.Ico (a' N j) (b' N j)) =
              Finset.Ico (a' N j) (b' N j) := by
            ext n; simp only [Finset.mem_filter, Finset.mem_Ico]
            have hle := (hab'_dvd N hN j).2.1
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Nat.zero_le _, lt_of_lt_of_le h.2 hle⟩, h⟩⟩
          rw [hfil]
        rw [hbulk_part, htail_part]
      have htele_bulk : dFn θ * ∑ n ∈ Finset.Ico 0 (K_N N),
            (ε ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ) =
          A₀ θ * (eUnit ((K_N N : ℝ) * θ) - 1) := by
        rw [hdFn_fac θ, mul_assoc]
        have h0 : Finset.Ico 0 (K_N N) = Finset.Ico (0 * D) (((N + 1) / D) * D) := by
          simp [K_N]
        rw [h0, mul_eUnit_D_sub_one_geom_block D hD1 ε θ 0 ((N + 1) / D) (Nat.zero_le _)]
        simp only [zero_mul, Nat.cast_zero, eUnit_zero]
        have hK_cast : ((((N + 1) / D) * D : ℕ) : ℝ) = (K_N N : ℝ) := rfl
        rw [hK_cast, ← mul_assoc, hA₀_fin θ, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_left_comm, ← eUnit_add]; congr 2; push_cast; ring
      have htele_tail : dFn θ * ∑ m ∈ Finset.range rTop,
            (tail m : ℂ) * eUnit (((K_N N + m : ℕ) : ℝ) * θ) =
          (dFn θ * ∑ m ∈ Finset.range rTop, (tail m : ℂ) * eUnit ((m : ℝ) * θ)) *
            eUnit ((K_N N : ℝ) * θ) := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_assoc, ← eUnit_add]; congr 2; push_cast; ring
      rw [hQ_split, mul_add, mul_add, htele_bulk, Finset.mul_sum,
        Finset.sum_congr rfl (fun j _ ↦ htele_j N hN j θ), htele_tail]
      simp_rw [hB_grp_formula N _ θ, add_mul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hsum1 : ∑ idx : Fin (l_τ + 1),
            (if idx = 0 then -A₀ θ else if idx = jₗ then A₀ θ else 0) *
              eUnit ((r_int N idx : ℝ) * θ) =
          A₀ θ * (eUnit ((K_N N : ℝ) * θ) - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (l_τ + 1))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjₗ_ne0, Finset.mem_univ jₗ⟩)]
        have hrest0 : ∑ idx ∈ (Finset.univ.erase 0).erase jₗ,
            (if idx = 0 then -A₀ θ else if idx = jₗ then A₀ θ else 0) *
              eUnit ((r_int N idx : ℝ) * θ) = 0 :=
          Finset.sum_eq_zero fun idx hidx ↦ by
            have h1 := (Finset.mem_erase.mp hidx).1
            have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1
            simp [h1, h2]
        rw [hrest0, add_zero]
        simp only [↓reduceIte, hjₗ_ne0, hr_int0, hr_int_last, Nat.cast_zero, zero_mul, eUnit_zero,
          mul_one]
        ring
      have hsum2 : ∑ idx : Fin (l_τ + 1),
            (if idx = jₗ then dFn θ * ∑ m ∈ Finset.range rTop,
              (tail m : ℂ) * eUnit ((m : ℝ) * θ) else 0) *
              eUnit ((r_int N idx : ℝ) * θ) =
          (dFn θ * ∑ m ∈ Finset.range rTop, (tail m : ℂ) * eUnit ((m : ℝ) * θ)) *
            eUnit ((K_N N : ℝ) * θ) := by
        rw [Finset.sum_eq_single jₗ (fun idx _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ jₗ) h)]
        simp [hr_int_last]
      have hsum3 : ∑ idx : Fin (l_τ + 1),
            (∑ j : Fin L', if τ j = ρ_τ idx then
              Δ_fn j θ * (eUnit ((((b' N j : ℤ) - (r_int N idx : ℤ) : ℤ) : ℝ) * θ) -
                eUnit ((((a' N j : ℤ) - (r_int N idx : ℤ) : ℤ) : ℝ) * θ))
            else 0) * eUnit ((r_int N idx : ℝ) * θ) =
          ∑ j : Fin L', Δ_fn j θ * (eUnit ((b' N j : ℝ) * θ) - eUnit ((a' N j : ℝ) * θ)) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hτ_in : τ j ∈ Set.range ρ_τ := by
          change τ j ∈ Set.range (P_set.orderEmbOfFin hP_card_eq)
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem τ (Finset.mem_univ j)))
        rcases hτ_in with ⟨idx₀, hidx₀⟩
        rw [Finset.sum_eq_single idx₀
          (fun idx _ hne ↦ by
            have hne_τ : τ j ≠ ρ_τ idx := fun h ↦ hne (hρ_τ_mono.injective (hidx₀.trans h).symm)
            simp [hne_τ])
          (fun h ↦ absurd (Finset.mem_univ idx₀) h)]
        simp only [hidx₀.symm, ↓reduceIte, mul_assoc, sub_mul, ← eUnit_add]
        congr 1; congr 1 <;> (congr 1; push_cast; ring)
      rw [hsum1, hsum2, hsum3]; ring
    have hG_sin_re : ∀ N ∈ S₄, ∀ θ : ℝ,
        (∑ idx : Fin (l_τ + 1), B_grp N idx θ * eUnit ((r_int N idx : ℝ) * θ)).im =
          2 * Real.sin (Real.pi * (D : ℝ) * θ) * ((Q N).eval (eUnit θ)).re := fun N hN θ ↦ by
      rw [hdFn_Q_eq N hN θ, hdFn_sin θ]
      set z := (Q N).eval (eUnit θ)
      simp only [Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    let R_coeff : Finset ℂ := {-2, -1, 0, 1, 2}
    have hmem_pm1 : ∀ z : ℤ, z ∈ R → (z : ℂ) ∈ R_coeff ∧ ((-z : ℤ) : ℂ) ∈ R_coeff := by
      intro z hz; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [R_coeff]
    have hδ_in_R : ∀ (j : Fin L') (m : Fin D),
        (δ j m : ℂ) ∈ R_coeff ∧ ((-δ j m : ℤ) : ℂ) ∈ R_coeff := fun j m ↦ by
      rcases Nat.even_or_odd m.val with hev | hod
      · simp [R_coeff, (hδ_vals j m).1 hev]
      · rcases (hδ_vals j m).2 hod with h0 | h2
        · simp [R_coeff, h0]
        · rcases (hε_par m).1 hod with he1 | he1 <;> (rw [h2, he1]; simp [R_coeff])
    have hcoeff_mem : ∀ (idx : Fin (l_τ + 1)) (k : ℕ), k < K_max →
        (coeff_nat idx k : ℂ) ∈ R_coeff := fun idx k hk ↦ by
      simp only [coeff_nat, hk, ↓reduceDIte]
      rcases e_ι ⟨k, hk⟩ with m | ((m | m) | (p | p))
      · dsimp only [coeff_ι]
        split_ifs
        · exact (hmem_pm1 _ (hε_R ⟨0, hl1⟩ m)).2
        · exact (hmem_pm1 _ (hε_R ⟨0, hl1⟩ m)).1
        · simp [R_coeff]
      · dsimp only [coeff_ι]
        split_ifs <;> [exact (hmem_pm1 _ (htail_in_R m)).1; simp [R_coeff]]
      · dsimp only [coeff_ι]
        split_ifs <;> [exact (hmem_pm1 _ (htail_in_R m)).2; simp [R_coeff]]
      · dsimp only [coeff_ι]; split_ifs <;> [exact (hδ_in_R p.1 p.2).1; simp [R_coeff]]
      · dsimp only [coeff_ι]; split_ifs <;> [exact (hδ_in_R p.1 p.2).2; simp [R_coeff]]
    have hshift_oN : ∀ (u : ℕ → ℕ) (idx : Fin (l_τ + 1)) (c : ℤ),
        Filter.Tendsto (fun N : ℕ ↦ (u N : ℝ) / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal S₄) (nhds (ρ_τ idx)) →
        Filter.Tendsto (fun N : ℕ ↦ |(((u N : ℤ) - (r_int N idx : ℤ) + c : ℤ) : ℝ)| / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal S₄) (nhds 0) := fun u idx c hu_lim ↦ by
      have h1 := hu_lim.sub (hr_int_lim idx); rw [sub_self] at h1
      have h2 := h1.add (((tendsto_const_nhds (x := (c : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop : Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop)
        ).mono_left inf_le_left)
      rw [add_zero] at h2
      have h3 := h2.abs; rw [abs_zero] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.Eventually.filter_mono inf_le_left
        (Filter.eventually_ge_atTop 1)] with N hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hdiv_eq : ((u N : ℝ) / (N : ℝ) - (r_int N idx : ℝ) / (N : ℝ) + (c : ℝ) / (N : ℝ)) =
          (((u N : ℤ) - (r_int N idx : ℤ) + c : ℤ) : ℝ) / (N : ℝ) := by
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        push_cast; field_simp [hNne]
      rw [hdiv_eq, abs_div, abs_of_pos hNpos]
    have hfreq_oN : ∀ idx : Fin (l_τ + 1), Filter.Tendsto
        (fun N : ℕ ↦ (∑ k ∈ Finset.range K_max, |(freq_nat N idx k : ℝ)|) / (N : ℝ))
        (Filter.atTop ⊓ Filter.principal S₄) (nhds 0) := fun idx ↦ by
      have hconst_lim : ∀ c : ℤ, Filter.Tendsto (fun N : ℕ ↦ |(c : ℝ)| / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal S₄) (nhds 0) := fun c ↦
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop :
            Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop)
          ).mono_left inf_le_left
      have hterm_lim : ∀ k ∈ Finset.range K_max, Filter.Tendsto
          (fun N : ℕ ↦ |(freq_nat N idx k : ℝ)| / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal S₄) (nhds 0) := fun k hk ↦ by
        have hk_lt : k < K_max := Finset.mem_range.mp hk
        simp only [freq_nat, hk_lt, ↓reduceDIte]
        rcases e_ι ⟨k, hk_lt⟩ with m | ((m | m) | (p | p))
        · exact hconst_lim _
        · exact hconst_lim _
        · exact hconst_lim _
        · dsimp only [freq_ι]; split_ifs with hτ_eq
          · exact hshift_oN (fun N ↦ b' N p.1) idx ((p.2.val : ℤ) - (M_D : ℤ))
              (hτ_eq ▸ hb'_lim p.1)
          · simpa using hconst_lim 0
        · dsimp only [freq_ι]; split_ifs with hτ_eq
          · exact hshift_oN (fun N ↦ a' N p.1) idx ((p.2.val : ℤ) - (M_D : ℤ))
              (hτ_eq ▸ ha'_lim p.1)
          · simpa using hconst_lim 0
      have hsum_lim := tendsto_finsetSum (Finset.range K_max) hterm_lim
      simp only [Finset.sum_const_zero] at hsum_lim
      exact hsum_lim.congr' (Filter.Eventually.of_forall fun N ↦ (Finset.sum_div _ _ _).symm)
    let ι_pair := ι_term ⊕ ι_term
    let e_pair : Fin (Fintype.card ι_pair) ≃ ι_pair := (Fintype.equivFin ι_pair).symm
    let c₀_pair : Fin (Fintype.card ι_pair) → ℂ := fun i ↦
      match e_pair i with | Sum.inl x => (coeff_ι 0 x : ℂ) | Sum.inr _ => 0
    let c_l_pair : Fin (Fintype.card ι_pair) → ℂ := fun i ↦
      match e_pair i with | Sum.inl _ => 0 | Sum.inr x => (coeff_ι jₗ x : ℂ)
    let f_pair : ℕ → Fin (Fintype.card ι_pair) → ℤ := fun N i ↦
      match e_pair i with | Sum.inl x => freq_ι N 0 x | Sum.inr x => freq_ι N jₗ x
    have hB0_pair : ∀ N ∈ S₄, ∀ θ : ℝ,
        B_grp N 0 θ = ∑ i : Fin (Fintype.card ι_pair), c₀_pair i * eUnit ((f_pair N i : ℝ) * θ) :=
      fun N _ θ ↦ by
        rw [hB_grp_ι N 0 θ]; symm
        rw [e_pair.sum_comp (fun y : ι_pair ↦
          (match y with | Sum.inl x => (coeff_ι 0 x : ℂ) | Sum.inr _ => 0) *
            eUnit (((match y with
              | Sum.inl x => freq_ι N 0 x
              | Sum.inr x => freq_ι N jₗ x : ℤ) : ℝ) * θ))]
        dsimp only [ι_pair]; rw [Fintype.sum_sum_type]; simp
    have hBl_pair : ∀ N ∈ S₄, ∀ θ : ℝ,
        B_grp N jₗ θ = ∑ i : Fin (Fintype.card ι_pair), c_l_pair i * eUnit ((f_pair N i : ℝ) * θ) :=
      fun N _ θ ↦ by
        rw [hB_grp_ι N jₗ θ]; symm
        rw [e_pair.sum_comp (fun y : ι_pair ↦
          (match y with | Sum.inl _ => (0 : ℂ) | Sum.inr x => (coeff_ι jₗ x : ℂ)) *
            eUnit (((match y with
              | Sum.inl x => freq_ι N 0 x
              | Sum.inr x => freq_ι N jₗ x : ℤ) : ℝ) * θ))]
        dsimp only [ι_pair]; rw [Fintype.sum_sum_type]; simp
    let C_big : ℕ := (d_Q + 1) + (D + 1)
    rcases kronecker_dichotomy_eUnit_norm_im hS₄_inf c₀_pair c_l_pair f_pair
        (fun N ↦ B_grp N 0) (fun N ↦ B_grp N jₗ) hB0_pair hBl_pair with
      ⟨S₅, κ, hS₅_sub, hS₅_inf, hκ_pos, hgap_N⟩ | ⟨S₅, hS₅_sub, hS₅_inf, hle_all_N⟩
    · choose γ_fn hγ_mem hγ_gap using fun N (hN : N ∈ S₅) ↦ hgap_N N hN
      let γ_tot : ℕ → ℝ := fun N ↦ if h : N ∈ S₅ then γ_fn N h else 0
      rcases exists_many_zeros_of_lem2_signchange (D_term := K_max) hl_τ1 (R := R_coeff) hS₅_inf
          hρ_τ_mono hρ_τ0 hρ_τl (K := fun _ _ ↦ K_max) (fun _ _ _ ↦ le_rfl)
          (coeff := fun _ idx k ↦ (coeff_nat idx k : ℂ)) (fun _ _ idx k hk ↦ hcoeff_mem idx k hk)
          (freq := fun N idx k ↦ (freq_nat N idx k : ℝ))
          (fun idx ↦ (hfreq_oN idx).mono_left
            (inf_le_inf_left _ (Filter.principal_mono.mpr hS₅_sub)))
          (r := fun N idx ↦ (r_int N idx : ℝ)) (fun N _ ↦ by simp [hr_int0])
          (fun idx ↦ (hr_int_lim idx).mono_left
            (inf_le_inf_left _ (Filter.principal_mono.mpr hS₅_sub)))
          (γ := γ_tot) (fun N hN ↦ by dsimp only [γ_tot]; rw [dite_eq_left hN]; exact hγ_mem N hN)
          (Or.inl ⟨κ, hκ_pos, fun N hN ↦ by
            dsimp only [γ_tot]; rw [dite_eq_left hN]; exact hγ_gap N hN⟩)
          C_big with
        ⟨N, hNS₅, hzeros⟩
      have hNS₄ : N ∈ S₄ := hS₅_sub hNS₅
      have hge_Q := encard_trigZeroCount_ge_of_sin_mul_zeros hD1 (Q N) (hG_sin_re N hNS₄) hzeros
      have hle_nat : d_Q + 1 ≤ d_Q := ENat.natCast_le_natCast.mp
        (hge_Q.trans (hQ_roots N (hS''_S (hS₄_S'' hNS₄))))
      omega
    · let K₀_set : ℕ → Finset ℕ := fun N ↦
        (Finset.univ.filter (fun j : Fin L' ↦ τ j = 0)).biUnion fun j ↦
          (Finset.Ico (a' N j) (b' N j)).filter fun n ↦ δ j ⟨n % D, Nat.mod_lt n hD1⟩ ≠ 0
      let K_l_set : ℕ → Finset ℕ := fun N ↦
        (Finset.univ.filter (fun j : Fin L' ↦ τ j = 1)).biUnion fun j ↦
          ((Finset.Ico (a' N j) (b' N j)).filter
            (fun n ↦ δ j ⟨n % D, Nat.mod_lt n hD1⟩ ≠ 0)).image fun n ↦ K_N N - n
      have hdisj_a' : ∀ N ∈ S₄, Pairwise fun j₁ j₂ : Fin L' ↦
          Disjoint (Finset.Ico (a' N j₁) (b' N j₁)) (Finset.Ico (a' N j₂) (b' N j₂)) :=
        fun N hN j₁ j₂ hne ↦
          ((hcor N (hS₄_S'' hN)).2.2.1 hne).mono
            (fun n hn ↦ by
              simp only [Finset.mem_Ico, a', b', min_le_iff, lt_min_iff] at hn ⊢
              exact ⟨hn.1.elim id (fun h ↦ absurd hn.2.2 (not_lt_of_ge h)), hn.2.1⟩)
            (fun n hn ↦ by
              simp only [Finset.mem_Ico, a', b', min_le_iff, lt_min_iff] at hn ⊢
              exact ⟨hn.1.elim id (fun h ↦ absurd hn.2.2 (not_lt_of_ge h)), hn.2.1⟩)
      have hB0_untel : ∀ N ∈ S₄, ∀ θ : ℝ,
          B_grp N 0 θ = -A₀ θ + dFn θ * ∑ n ∈ K₀_set N,
            (-2 * εZ (n : ℤ) : ℂ) * eUnit ((n : ℝ) * θ) := fun N hN θ ↦ by
        rw [hB_grp_formula N 0 θ]
        simp only [↓reduceIte, hjₗ_ne0.symm, add_zero, hρ_τ0, hr_int0, Nat.cast_zero, sub_zero]
        congr 1
        have hbiU : dFn θ * ∑ n ∈ K₀_set N, (-2 * εZ (n : ℤ) : ℂ) * eUnit ((n : ℝ) * θ) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin L' ↦ τ j = 0),
              dFn θ * ∑ n ∈ Finset.Ico (a' N j) (b' N j),
                (δ j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ) := by
          dsimp only [K₀_set]
          rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦
            (hdisj_a' N hN hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hnz : δ j ⟨n % D, Nat.mod_lt n hD1⟩ = 0
          · simp [hnz]
          · rw [ite_eq_left hnz, hεZ_nat n]
            rcases Nat.even_or_odd (n % D) with hev | hod
            · exact absurd ((hδ_vals j ⟨n % D, Nat.mod_lt n hD1⟩).1 hev) hnz
            · rcases (hδ_vals j ⟨n % D, Nat.mod_lt n hD1⟩).2 hod with h0 | h2
              · exact absurd h0 hnz
              · rw [h2]; push_cast; ring
        rw [hbiU, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [htele_j N hN j θ, Int.cast_natCast, Int.cast_natCast]
      have hBl_untel : ∀ N ∈ S₄, ∀ θ : ℝ,
          B_grp N jₗ θ = A₀ θ + dFn θ *
            ((∑ m ∈ Finset.range rTop, (tail m : ℂ) * eUnit ((m : ℝ) * θ)) +
              ∑ k ∈ K_l_set N, (2 * εZ (k : ℤ) : ℂ) * eUnit (-(k : ℝ) * θ)) := fun N hN θ ↦ by
        rw [hB_grp_formula N jₗ θ]
        simp only [hjₗ_ne0, ↓reduceIte, hρ_τl, hr_int_last, mul_add, add_assoc]
        congr 2
        have hbiU : dFn θ * ∑ k ∈ K_l_set N, (2 * εZ (k : ℤ) : ℂ) * eUnit (-(k : ℝ) * θ) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin L' ↦ τ j = 1),
              (dFn θ * ∑ n ∈ Finset.Ico (a' N j) (b' N j),
                (δ j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ)) *
                eUnit (-(K_N N : ℝ) * θ) := by
          dsimp only [K_l_set]
          have hdisj_img : ∀ j₁ ∈ Finset.univ.filter (fun j : Fin L' ↦ τ j = 1),
              ∀ j₂ ∈ Finset.univ.filter (fun j : Fin L' ↦ τ j = 1), j₁ ≠ j₂ →
              Disjoint (((Finset.Ico (a' N j₁) (b' N j₁)).filter
                  (fun n ↦ δ j₁ ⟨n % D, Nat.mod_lt n hD1⟩ ≠ 0)).image (fun n ↦ K_N N - n))
                (((Finset.Ico (a' N j₂) (b' N j₂)).filter
                  (fun n ↦ δ j₂ ⟨n % D, Nat.mod_lt n hD1⟩ ≠ 0)).image (fun n ↦ K_N N - n)) :=
            fun j₁ _ j₂ _ hne ↦ by
              rw [Finset.disjoint_left]; intro k hk₁ hk₂
              rcases Finset.mem_image.mp hk₁ with ⟨n₁, hn₁, rfl⟩
              rcases Finset.mem_image.mp hk₂ with ⟨n₂, hn₂, heq⟩
              have hn₁_lt : n₁ < K_N N := lt_of_lt_of_le (Finset.mem_Ico.mp
                (Finset.mem_filter.mp hn₁).1).2 (hab'_dvd N hN j₁).2.1
              have hn₂_lt : n₂ < K_N N := lt_of_lt_of_le (Finset.mem_Ico.mp
                (Finset.mem_filter.mp hn₂).1).2 (hab'_dvd N hN j₂).2.1
              have hn_eq : n₁ = n₂ := by omega
              subst hn_eq
              exact Finset.disjoint_left.mp (hdisj_a' N hN hne)
                (Finset.mem_filter.mp hn₁).1 (Finset.mem_filter.mp hn₂).1
          rw [Finset.sum_biUnion hdisj_img, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_image (fun n₁ hn₁ n₂ hn₂ heq ↦ by
            have h1 := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hn₁).1).2
              (hab'_dvd N hN j).2.1
            have h2 := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hn₂).1).2
              (hab'_dvd N hN j).2.1
            omega)]
          rw [mul_assoc, Finset.sum_mul, Finset.sum_filter]
          congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn_lt : n < K_N N := lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 (hab'_dvd N hN j).2.1
          by_cases hnz : δ j ⟨n % D, Nat.mod_lt n hD1⟩ = 0
          · simp [hnz]
          · rw [ite_eq_left hnz]
            have hε_sub : εZ ((K_N N - n : ℕ) : ℤ) = -ε ⟨n % D, Nat.mod_lt n hD1⟩ := by
              rw [Nat.cast_sub hn_lt.le]
              have hq_per : ∀ q : ℕ, ∀ z : ℤ, εZ (z + (q : ℕ) * (2 * M_D : ℤ)) = εZ z := fun q ↦ by
                induction q with
                | zero => simp
                | succ q ih =>
                  intro z
                  rw [show z + ((q + 1 : ℕ) : ℤ) * (2 * M_D : ℤ) =
                    (z + (q : ℕ) * (2 * M_D : ℤ)) + (2 * M_D : ℤ) by push_cast; ring,
                    hεZ_per, ih]
              have hK_eq : (K_N N : ℤ) = (((N + 1) / D : ℕ) : ℤ) * (2 * M_D : ℤ) := by
                dsimp only [K_N]; rw [hD_two_M]; push_cast; ring
              rw [hK_eq, show (((N + 1) / D : ℕ) : ℤ) * (2 * M_D : ℤ) - (n : ℤ) =
                -(n : ℤ) + (((N + 1) / D : ℕ) : ℤ) * (2 * M_D : ℤ) by ring,
                hq_per, hεZ_symm, hεZ_nat]
            rcases Nat.even_or_odd (n % D) with hev | hod
            · exact absurd ((hδ_vals j ⟨n % D, Nat.mod_lt n hD1⟩).1 hev) hnz
            · rcases (hδ_vals j ⟨n % D, Nat.mod_lt n hD1⟩).2 hod with h0 | h2
              · exact absurd h0 hnz
              · have he : eUnit (-((K_N N - n : ℕ) : ℝ) * θ) =
                    eUnit ((n : ℝ) * θ) * eUnit (-(K_N N : ℝ) * θ) := by
                  rw [← eUnit_add, Nat.cast_sub hn_lt.le]; congr 1; ring
                rw [hε_sub, h2, he]; push_cast; ring
        rw [hbiU, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [htele_j N hN j θ, mul_assoc, sub_mul, ← eUnit_add, ← eUnit_add]
        congr 1; congr 1 <;> (congr 1; push_cast; ring)
      have hK0_odd : ∀ N ∈ S₄, ∀ n ∈ K₀_set N, Odd n := fun N _ n hn ↦ by
        rcases Finset.mem_biUnion.mp hn with ⟨j, _, hnj⟩
        have hnz := (Finset.mem_filter.mp hnj).2
        rcases Nat.even_or_odd (n % D) with hev | ⟨u, hu⟩
        · exact absurd ((hδ_vals j ⟨n % D, Nat.mod_lt n hD1⟩).1 hev) hnz
        · have hdiv := Nat.div_add_mod n D
          have hDq : D * (n / D) = 2 * (M_D * (n / D)) := by rw [hD_two_M]; ring
          exact ⟨M_D * (n / D) + u, by omega⟩
      have hKl_odd : ∀ N ∈ S₄, ∀ k ∈ K_l_set N, Odd k := fun N hN k hk ↦ by
        rcases Finset.mem_biUnion.mp hk with ⟨j, _, hkj⟩
        rcases Finset.mem_image.mp hkj with ⟨n, hn, rfl⟩
        have hn_lt : n < K_N N := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
          (hab'_dvd N hN j).2.1
        have hnz := (Finset.mem_filter.mp hn).2
        rcases Nat.even_or_odd (n % D) with hev | ⟨u, hu⟩
        · exact absurd ((hδ_vals j ⟨n % D, Nat.mod_lt n hD1⟩).1 hev) hnz
        · have hdiv := Nat.div_add_mod n D
          have hDq : D * (n / D) = 2 * (M_D * (n / D)) := by rw [hD_two_M]; ring
          have hn_od : Odd n := ⟨M_D * (n / D) + u, by omega⟩
          have hKN_ev : Even (K_N N) := ⟨((N + 1) / D) * M_D, by dsimp [K_N]; rw [hD_two_M]; ring⟩
          rcases hn_od with ⟨v₁, hv₁⟩; rcases hKN_ev with ⟨v₂, hv₂⟩
          exact ⟨v₂ - v₁ - 1, by omega⟩
      let B_l_star : ℝ → ℂ := fun θ ↦
        A₀ θ + dFn θ * ∑ m ∈ Finset.range rTop, (tail m : ℂ) * eUnit ((m : ℝ) * θ)
      have hbal_S₅ : ∀ N ∈ S₅,
          B_grp N 0 = (fun θ ↦ -A₀ θ) ∧ B_grp N jₗ = B_l_star ∧
          ∀ θ : ℝ, ‖B_l_star θ‖ = |(-A₀ θ).im| := fun N hN ↦ by
        have hNS₄ : N ∈ S₄ := hS₅_sub hN
        have hle_pt : ∀ θ : ℝ,
            ‖A₀ θ + (eUnit ((M_D : ℝ) * θ) - eUnit (-(M_D : ℝ) * θ)) *
                ((∑ m ∈ Finset.range rTop, (tail m : ℂ) * eUnit ((m : ℝ) * θ)) +
                  ∑ k ∈ K_l_set N, (2 * εZ (k : ℤ) : ℂ) * eUnit (-(k : ℝ) * θ))‖ ≤
              |(-A₀ θ + (eUnit ((M_D : ℝ) * θ) - eUnit (-(M_D : ℝ) * θ)) *
                ∑ n ∈ K₀_set N, (-2 * εZ (n : ℤ) : ℂ) * eUnit ((n : ℝ) * θ)).im| := fun θ ↦ by
          have h := hle_all_N N hN θ
          rwa [hBl_untel N hNS₄ θ, hB0_untel N hNS₄ θ] at h
        rcases exists_abs_Bl_gt_abs_im_B0 hMD2 hrTop_lt hrTop_even εZ hεZ_per hεZ_symm
            hεZ_odd hεZ_even (K₀_set N) (K_l_set N) (hK0_odd N hNS₄) (hKl_odd N hNS₄)
            tail htail_spec hle_pt with
          ⟨hKl_emp, _, hK0_emp, hnorm_eq⟩
        refine ⟨by ext θ; rw [hB0_untel N hNS₄ θ, hK0_emp]; simp,
          by ext θ; rw [hBl_untel N hNS₄ θ, hKl_emp]; simp [B_l_star], fun θ ↦ ?_⟩
        have hn := hnorm_eq θ
        dsimp only at hn
        rw [hKl_emp, hK0_emp, Finset.sum_empty, add_zero, Finset.sum_empty, mul_zero,
          add_zero] at hn
        exact hn
      by_cases hint_inf : ∃ idx : Fin (l_τ + 1), 0 < idx.val ∧ idx.val < l_τ ∧
          {N ∈ S₅ | ∃ θ₀ : ℝ, B_grp N idx θ₀ ≠ 0}.Infinite
      · rcases hint_inf with ⟨idx_mid, hmid_pos, hmid_lt, hS₆_inf⟩
        let S₆ : Set ℕ := {N ∈ S₅ | ∃ θ₀ : ℝ, B_grp N idx_mid θ₀ ≠ 0}
        have hS₆_sub5 : S₆ ⊆ S₅ := Set.sep_subset _ _
        have hS₆_sub4 : S₆ ⊆ S₄ := hS₆_sub5.trans hS₅_sub
        have hex_γ6 : ∀ N ∈ S₆, ∃ γ ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ‖B_grp N idx_mid γ‖ :=
          fun N hN ↦ exists_unit_norm_ge_one_of_int_eUnit_sum hN.2
        choose γ6 hγ6_mem hγ6_ge using hex_γ6
        let γ_tot6 : ℕ → ℝ := fun N ↦ if h : N ∈ S₆ then γ6 N h else 0
        rcases exists_many_zeros_of_lem2_signchange (D_term := K_max) hl_τ1 (R := R_coeff) hS₆_inf
            hρ_τ_mono hρ_τ0 hρ_τl (K := fun _ _ ↦ K_max) (fun _ _ _ ↦ le_rfl)
            (coeff := fun _ idx k ↦ (coeff_nat idx k : ℂ)) (fun _ _ idx k hk ↦ hcoeff_mem idx k hk)
            (freq := fun N idx k ↦ (freq_nat N idx k : ℝ))
            (fun idx ↦ (hfreq_oN idx).mono_left
              (inf_le_inf_left _ (Filter.principal_mono.mpr hS₆_sub4)))
            (r := fun N idx ↦ (r_int N idx : ℝ)) (fun N _ ↦ by simp [hr_int0])
            (fun idx ↦ (hr_int_lim idx).mono_left
              (inf_le_inf_left _ (Filter.principal_mono.mpr hS₆_sub4)))
            (γ := γ_tot6) (fun N hN ↦ by
              dsimp only [γ_tot6]; rw [dite_eq_left hN]; exact hγ6_mem N hN)
            (Or.inr ⟨idx_mid, hmid_pos, hmid_lt, fun N hN ↦ by
              dsimp only [γ_tot6]; rw [dite_eq_left hN]
              have hb := hbal_S₅ N (hS₆_sub5 hN)
              have heq_n : ‖B_grp N jₗ (γ6 N hN)‖ = |(B_grp N 0 (γ6 N hN)).im| := by
                rw [hb.1, hb.2.1]; exact hb.2.2 (γ6 N hN)
              exact ⟨heq_n.ge, hγ6_ge N hN⟩⟩)
            C_big with
          ⟨N, hNS₆, hzeros⟩
        have hNS₄ : N ∈ S₄ := hS₆_sub4 hNS₆
        have hge_Q := encard_trigZeroCount_ge_of_sin_mul_zeros hD1 (Q N) (hG_sin_re N hNS₄) hzeros
        have hle_nat : d_Q + 1 ≤ d_Q := ENat.natCast_le_natCast.mp
          (hge_Q.trans (hQ_roots N (hS''_S (hS₄_S'' hNS₄))))
        omega
      · push Not at hint_inf
        have hev_int0 : ∀ᶠ N in Filter.atTop ⊓ Filter.principal S₅,
            ∀ idx : Fin (l_τ + 1), 0 < idx.val → idx.val < l_τ → ∀ θ : ℝ, B_grp N idx θ = 0 := by
          rw [Filter.eventually_all]; intro idx
          by_cases hmid : 0 < idx.val ∧ idx.val < l_τ
          · have hfin := hint_inf idx hmid.1 hmid.2
            let N_top : ℕ := (hfin.toFinset.sup id) + 1
            filter_upwards [Filter.eventually_inf_principal.mpr
                (Filter.Eventually.of_forall fun _ h ↦ h),
              Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop N_top)] with
              N hNS₅ hge _ _ θ
            by_contra hnz
            have hle_sup : N ≤ hfin.toFinset.sup id :=
              Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ⟨hNS₅, θ, hnz⟩)
            dsimp only [N_top] at hge; omega
          · exact Filter.Eventually.of_forall fun _ hp hl ↦ absurd ⟨hp, hl⟩ hmid
        have hA₀_conj : ∀ θ : ℝ, starRingEnd ℂ (A₀ θ) = -A₀ θ := fun θ ↦ by
          rw [hA₀_fin θ, map_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun m _ ↦ oddModNeg hD1 m)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun m₁ _ m₂ _ heq ↦ by have h := congrArg (oddModNeg hD1) heq; simpa using h)
            (fun m _ ↦ ⟨oddModNeg hD1 m, Finset.mem_univ _, oddModNeg_involutive hD1 m⟩)
            (fun m _ ↦ by
              rw [map_mul, map_intCast, ← eUnit_neg]
              by_cases hm0 : m.val = 0
              · have hm_eq : m = ⟨0, hD1⟩ := Fin.ext hm0
                have hneg_eq : oddModNeg hD1 m = ⟨0, hD1⟩ :=
                  Fin.ext (by rw [oddModNeg_val]; simp [hm0])
                rw [hneg_eq, hm_eq, (hε_par ⟨0, hD1⟩).2 ⟨0, rfl⟩]; simp
              · have hm_lt := m.isLt
                have hneg_val : (oddModNeg hD1 m).val = D - m.val := by
                  rw [oddModNeg_val]; exact Nat.mod_eq_of_lt (by omega)
                have ha : ε m = -ε (oddModNeg hD1 m) := hε_anti m
                rw [ha, Int.cast_neg, hneg_val, Nat.cast_sub hm_lt.le, neg_mul]
                congr 2
                rw [show -((((m.val : ℤ) - (M_D : ℤ) : ℤ) : ℝ) * θ) =
                  ((((D : ℤ) - (m.val : ℤ) - (M_D : ℤ) : ℤ) : ℝ) * θ) by
                    have hDR : (D : ℝ) = 2 * (M_D : ℝ) := by exact_mod_cast hD_two_M
                    push_cast; rw [hDR]; ring])
        have hA₀_re : ∀ θ : ℝ, (A₀ θ).re = 0 := fun θ ↦ by
          have h := congrArg Complex.re (hA₀_conj θ)
          rw [Complex.conj_re, Complex.neg_re] at h; linarith
        have hA₀_0 : A₀ 0 = 0 := by
          apply Complex.ext
          · exact hA₀_re 0
          · rw [hA₀_fin 0]
            simp only [mul_zero, eUnit_zero, mul_one, Complex.im_sum, Complex.intCast_im,
              Finset.sum_const_zero, Complex.zero_im]
        have hex_r₀ : ∃ r₀ ∈ Finset.range D, A₀ ((r₀ : ℝ) / D) ≠ 0 := by
          let B_pat_ε : ℝ → ℂ := fun θ ↦ ∑ m : Fin D, (ε m : ℂ) * eUnit ((m.val : ℝ) * θ)
          by_contra! hall
          have hsum0 : ∑ r ∈ Finset.range D, ‖B_pat_ε ((r : ℝ) / D)‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hrel : A₀ ((r : ℝ) / D) =
                eUnit (-(M_D : ℝ) * ((r : ℝ) / D)) * B_pat_ε ((r : ℝ) / D) := by
              rw [hA₀_fin]; dsimp only [B_pat_ε]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [mul_left_comm, ← eUnit_add]; congr 2; push_cast; ring
            have h0 := hall r hr; rw [hrel, mul_eq_zero] at h0
            rcases h0 with he0 | hb0
            · exfalso; rw [eUnit_apply] at he0; exact Complex.exp_ne_zero _ he0
            · rw [hb0, norm_zero, zero_pow two_ne_zero]
          have hpos_sum : 0 < ∑ r ∈ Finset.range D, ‖B_pat_ε ((r : ℝ) / D)‖ ^ 2 := by
            dsimp only [B_pat_ε]
            rw [discrete_parseval_eUnit_int hD1 ε, odd_pat_sq_sum_eq_half hD_two_M ε hε_par]
            have hMDos : (0 : ℝ) < (M_D : ℝ) := by exact_mod_cast (by omega : 0 < M_D)
            have hDos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
            positivity
          linarith
        rcases hex_r₀ with ⟨r₀, hr₀_rng, hr₀_nz⟩
        have hr₀_pos : 0 < r₀ := Nat.pos_of_ne_zero fun h0 ↦ hr₀_nz (by subst h0; simpa using hA₀_0)
        have hr₀_lt : r₀ < D := Finset.mem_range.mp hr₀_rng
        let θ₀ : ℝ := (r₀ : ℝ) / (D : ℝ)
        have hθ₀_Ioo : θ₀ ∈ Set.Ioo (0 : ℝ) 1 := by
          have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
          exact ⟨div_pos (by exact_mod_cast hr₀_pos) hDpos,
            (div_lt_one hDpos).mpr (by exact_mod_cast hr₀_lt)⟩
        have hg_nz : (-A₀ θ₀).im ≠ 0 := fun him0 ↦ hr₀_nz (by
          apply Complex.ext
          · exact hA₀_re θ₀
          · rw [Complex.neg_im, neg_eq_zero] at him0; simpa using him0)
        have hg_cont : Continuous (fun θ : ℝ ↦ (-A₀ θ).im) :=
          Complex.continuous_im.comp ((continuous_finsetSum _ fun m _ ↦
            continuous_const.mul (continuous_eUnit_mul_b _)).neg)
        have hBl_cont : Continuous B_l_star :=
          (continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_eUnit_mul_b _)).add
            (((continuous_eUnit_mul_b _).sub (continuous_eUnit_mul_b _)).mul
              (continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_eUnit_mul_b _)))
        rcases hS₅_inf.nonempty with ⟨N_sample, hN_sample⟩
        have hnorm_bal : ∀ θ : ℝ, ‖B_l_star θ‖ = |(-A₀ θ).im| := (hbal_S₅ N_sample hN_sample).2.2
        have hev_K := encard_zeros_im_balanced_phase hg_cont hBl_cont hnorm_bal hθ₀_Ioo hg_nz C_big
        rcases Filter.eventually_atTop.mp hev_K with ⟨K_min, hK_min⟩
        have hev_N_big : ∀ᶠ N in Filter.atTop ⊓ Filter.principal S₅,
            N ∈ S₅ ∧ K_min + rTop ≤ N + 1 :=
          (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)).and
            (Filter.Eventually.filter_mono inf_le_left
              ((Filter.eventually_ge_atTop (K_min + rTop)).mono fun _ hN ↦ by omega))
        rcases (neBot_inf_princ hS₅_inf).nonempty_of_mem (hev_int0.and hev_N_big) with
          ⟨N, hN_int0, hNS₅, hN_Kmin⟩
        have hNS₄ : N ∈ S₄ := hS₅_sub hNS₅
        have hKN_ge : K_min ≤ K_N N := by have hk := hKN_eq N (hS₃'_sub hNS₄); omega
        have hG_two_term : ∀ θ : ℝ,
            (∑ idx : Fin (l_τ + 1), B_grp N idx θ * eUnit ((r_int N idx : ℝ) * θ)).im =
              (-A₀ θ).im + (B_l_star θ * eUnit ((K_N N : ℝ) * θ)).im := fun θ ↦ by
          rw [← Complex.add_im]; congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (l_τ + 1))),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjₗ_ne0, Finset.mem_univ jₗ⟩)]
          have hmid0 : ∑ idx ∈ (Finset.univ.erase 0).erase jₗ,
              B_grp N idx θ * eUnit ((r_int N idx : ℝ) * θ) = 0 :=
            Finset.sum_eq_zero fun idx hidx ↦ by
              have h1 := (Finset.mem_erase.mp hidx).1
              have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1
              have hp : 0 < idx.val := Nat.pos_of_ne_zero fun hv ↦ h2 (Fin.ext hv)
              have hlt : idx.val < l_τ := by
                have := idx.isLt; by_contra hge; exact h1 (Fin.ext (by dsimp [jₗ]; omega))
              rw [hN_int0 idx hp hlt θ, zero_mul]
          rw [hmid0, add_zero, (hbal_S₅ N hNS₅).1, (hbal_S₅ N hNS₅).2.1, hr_int0, hr_int_last,
            Nat.cast_zero, zero_mul, eUnit_zero, mul_one]
        have hzeros_G : ((C_big : ℕ) : ℕ∞) ≤ {θ ∈ Set.Icc (0 : ℝ) 1 |
            (∑ idx : Fin (l_τ + 1),
              B_grp N idx θ * eUnit ((r_int N idx : ℝ) * θ)).im = 0}.encard := by
          simp_rw [hG_two_term]; exact hK_min (K_N N) hKN_ge
        have hge_Q := encard_trigZeroCount_ge_of_sin_mul_zeros hD1 (Q N) (hG_sin_re N hNS₄) hzeros_G
        have hle_nat : d_Q + 1 ≤ d_Q := ENat.natCast_le_natCast.mp
          (hge_Q.trans (hQ_roots N (hS''_S (hS₄_S'' hNS₄))))
        omega
  · -- Case A: handled by `odd_caseA_contradiction`
    exact odd_caseA_contradiction hl1 hD1 hD_two_M hS'_inf Q
      (fun N hN ↦ hQ_roots N (hS'_sub hN)) hρ_mono hρ0 hρl hε_R hε_parity hQN hE_card hE_norm
      hCaseB

/-- Odd-degree filter limit (`main.tex:408-591`):
`Filter.Tendsto (fun M ↦ (minReciprocalLittlewoodZeros (2 * M + 1)).toNat) Filter.atTop`
`Filter.atTop`. -/
theorem tendsto_minReciprocalLittlewoodZeros_odd :
    Filter.Tendsto (fun M ↦ (minReciprocalLittlewoodZeros (2 * M + 1)).toNat)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro d
  rcases Filter.eventually_atTop.mp (eventually_lt_minReciprocalLittlewoodZeros_odd d) with
    ⟨M₀, hM₀⟩
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hlt := hM₀ M hM
  rw [← ENat.natCast_toNat (minReciprocalLittlewoodZeros_ne_top (2 * M + 1)), Nat.cast_lt] at hlt
  exact hlt.le

/-- Main Theorem (`main.tex:116-119`, ): for every `d : ℕ`, all sufficiently
large `N` satisfy `(d : ℕ∞) < minReciprocalLittlewoodZeros N`, i.e., every reciprocal Littlewood
polynomial of degree `N` has strictly more than `d` zeros on the unit circle. -/
theorem maintheorem (d : ℕ) :
    ∀ᶠ N in Filter.atTop, (d : ℕ∞) < minReciprocalLittlewoodZeros N := by
  rcases Filter.eventually_atTop.mp (eventually_lt_minReciprocalLittlewoodZeros_even d) with
    ⟨M₀, hEven⟩
  rcases Filter.eventually_atTop.mp (eventually_lt_minReciprocalLittlewoodZeros_odd d) with
    ⟨M₁, hOdd⟩
  rw [Filter.eventually_atTop]
  refine ⟨max (2 * M₀) (2 * M₁ + 1), fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd N with ⟨M, rfl⟩ | ⟨M, rfl⟩
  · rw [show M + M = 2 * M by omega]
    exact hEven M (by have := le_trans (le_max_left _ _) hN; omega)
  · exact hOdd M (by have := le_trans (le_max_right _ _) hN; omega)

/-- Filter-limit form of the Main Theorem (`main.tex:116-119`):
`Filter.Tendsto (fun N ↦ (minReciprocalLittlewoodZeros N).toNat) Filter.atTop Filter.atTop`. -/
theorem tendsto_minReciprocalLittlewoodZeros :
    Filter.Tendsto (fun N ↦ (minReciprocalLittlewoodZeros N).toNat)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro d
  rcases Filter.eventually_atTop.mp (maintheorem d) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hlt := hN₀ N hN
  rw [← ENat.natCast_toNat (minReciprocalLittlewoodZeros_ne_top N), Nat.cast_lt] at hlt
  exact hlt.le

end

end Papers.arxiv_2312_04454
