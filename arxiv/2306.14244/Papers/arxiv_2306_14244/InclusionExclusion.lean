module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongying Lin, Lu Zheng, Bo Zhou, "Largest
   and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs", arXiv:2306.14244,
   https://arxiv.org/abs/2306.14244. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14244.Preliminaries

/-!
# Inclusion-Exclusion Formula, Interlacing Remainder Identities, and Least-Eigenvector Attainment

Formalizes Section 3 (Lemma 3.1 `\label{ling}`), the shared interlacing polynomial expansion
`(Eq-22-4-11)`, the hypergraph remainder identity `(Eq-22-4-13)`, and compactness attainment for
`maxLeastEigenvectorCoord` from Hongying Lin, Lu Zheng, and Bo Zhou, *Largest and Least
H-Eigenvalues of Symmetric Tensors and Hypergraphs* (`arXiv:2306.14244v1`).

## Main declarations

- **Lemma 3.1 (`\label{ling}`, `\eqref{meed}`)**: `mixedSliceSum_eq_alternating_sliceSum`.
- **Interlacing remainder identities (`\eqref{Eq-22-4-11}`, `\eqref{Eq-22-4-13}`)**:
  `eval_sub_zeroOutside_eq`, `eval_zeroOutside_eq_of_isEigenvector`,
  `neg_interlacingRemainder_adjTensor`.
- **Least-eigenvector coordinate attainment**: `isLeastTensorEigenvector_neg`,
  `isLeastEigenvector_neg`, `exists_isLeastEigenvector_coord_eq_maxLeastEigenvectorCoord`.

## Source correspondence

- `main.tex`:
  - Lines 401–487 (`\label{ling}`, `\eqref{meed}`): `mixedSliceSum_eq_alternating_sliceSum`.
  - Lines 555–558 (`\eqref{Eq-22-4-11}`): `eval_sub_zeroOutside_eq`,
    `eval_zeroOutside_eq_of_isEigenvector`.
  - Lines 769–772 (`\eqref{Eq-22-4-13}`): `neg_interlacingRemainder_adjTensor`.
  - Lines 1447, 1458, 1488: `exists_isLeastEigenvector_coord_eq_maxLeastEigenvectorCoord`.
-/

public section

namespace Papers.arxiv_2306_14244

open scoped Finset Hypergraph

/-! ### Section 1: Inclusion-exclusion formula (Lemma 3.1) and shared interlacing identities -/

section InclusionExclusion

variable {k : ℕ} {V : Type*} [Fintype V]

/-- Homogeneous inclusion-exclusion identity expressing `mixedSliceSum A I s m x` as an
alternating binomial sum of `sliceSum A I (s + l) x` for any symmetric tensor `A` and
`s + m ≤ k`. -/
theorem mixedSliceSum_eq_alternating_sliceSum {A : Hypermatrix k V ℝ} (hA : A.IsSymmetric)
    (I : Finset V) (s m : ℕ) (hsm : s + m ≤ k) (x : V → ℝ) :
    mixedSliceSum A I s m x =
      ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ l * (m.choose l : ℝ) * sliceSum A I (s + l) x := by
  classical
  induction m generalizing s with
  | zero =>
    rw [mixedSliceSum_zero_right, Finset.range_one, Finset.sum_singleton]
    simp
  | succ j ih =>
    have hsj : s + j < k := by omega
    let p : Fin k := ⟨s + j, hsj⟩
    have hsplit : mixedSliceSum A I s (j + 1) x =
        mixedSliceSum A I s j x -
          ∑ idx : Fin k → V,
            if ((∀ r : Fin k, r.1 < s → idx r ∉ I) ∧
                (∀ r : Fin k, s ≤ r.1 → r.1 < s + j → idx r ∈ I)) ∧ idx p ∉ I
            then A idx * ∏ q : Fin k, x (idx q) else 0 := by
      rw [mixedSliceSum_apply, mixedSliceSum_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      by_cases hbase : (∀ r : Fin k, r.1 < s → idx r ∉ I) ∧
          (∀ r : Fin k, s ≤ r.1 → r.1 < s + j → idx r ∈ I)
      · by_cases hp : idx p ∈ I
        · have hall : (∀ r : Fin k, r.1 < s → idx r ∉ I) ∧
              (∀ r : Fin k, s ≤ r.1 → r.1 < s + (j + 1) → idx r ∈ I) := by
            refine ⟨hbase.1, fun r hr1 hr2 ↦ ?_⟩
            by_cases hrj : r.1 < s + j
            · exact hbase.2 r hr1 hrj
            · have hrp : r = p := Fin.ext (by dsimp [p]; omega)
              exact hrp ▸ hp
          have hnot : ¬ (((∀ r : Fin k, r.1 < s → idx r ∉ I) ∧
              (∀ r : Fin k, s ≤ r.1 → r.1 < s + j → idx r ∈ I)) ∧ idx p ∉ I) :=
            fun h ↦ h.2 hp
          rw [ite_eq_left hall, ite_eq_left hbase, ite_eq_right hnot, sub_zero]
        · have hnotall : ¬ ((∀ r : Fin k, r.1 < s → idx r ∉ I) ∧
              (∀ r : Fin k, s ≤ r.1 → r.1 < s + (j + 1) → idx r ∈ I)) :=
            fun hall ↦ hp (hall.2 p (by change s ≤ s + j; omega)
              (by change s + j < s + (j + 1); omega))
          have hboth : ((∀ r : Fin k, r.1 < s → idx r ∉ I) ∧
              (∀ r : Fin k, s ≤ r.1 → r.1 < s + j → idx r ∈ I)) ∧ idx p ∉ I := ⟨hbase, hp⟩
          rw [ite_eq_right hnotall, ite_eq_left hbase, ite_eq_left hboth, sub_self]
      · have hnotall : ¬ ((∀ r : Fin k, r.1 < s → idx r ∉ I) ∧
            (∀ r : Fin k, s ≤ r.1 → r.1 < s + (j + 1) → idx r ∈ I)) :=
          fun hall ↦ hbase ⟨hall.1, fun r hr1 hr2 ↦ hall.2 r hr1 (by omega)⟩
        have hnotboth : ¬ (((∀ r : Fin k, r.1 < s → idx r ∉ I) ∧
            (∀ r : Fin k, s ≤ r.1 → r.1 < s + j → idx r ∈ I)) ∧ idx p ∉ I) :=
          fun h ↦ hbase h.1
        rw [ite_eq_right hnotall, ite_eq_right hbase, ite_eq_right hnotboth, sub_zero]
    have hswap : (∑ idx : Fin k → V,
          if ((∀ r : Fin k, r.1 < s → idx r ∉ I) ∧
              (∀ r : Fin k, s ≤ r.1 → r.1 < s + j → idx r ∈ I)) ∧ idx p ∉ I
          then A idx * ∏ q : Fin k, x (idx q) else 0) =
        mixedSliceSum A I (s + 1) j x := by
      let q₀ : Fin k := ⟨s, by omega⟩
      let σ : Equiv.Perm (Fin k) := Equiv.swap q₀ p
      rw [mixedSliceSum_apply]
      symm
      rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl V))]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      change (if (∀ r : Fin k, r.1 < s + 1 → idx (σ r) ∉ I) ∧
          (∀ r : Fin k, s + 1 ≤ r.1 → r.1 < s + 1 + j → idx (σ r) ∈ I)
        then A (idx ∘ σ) * ∏ q : Fin k, x (idx (σ q)) else 0) = _
      have hprod : (∏ q : Fin k, x (idx (σ q))) = ∏ q : Fin k, x (idx q) :=
        Equiv.prod_comp σ (fun q ↦ x (idx q))
      rw [hA σ idx, hprod]
      have hcond : ((∀ r : Fin k, r.1 < s + 1 → idx (σ r) ∉ I) ∧
          (∀ r : Fin k, s + 1 ≤ r.1 → r.1 < s + 1 + j → idx (σ r) ∈ I)) ↔
          (((∀ r : Fin k, r.1 < s → idx r ∉ I) ∧
            (∀ r : Fin k, s ≤ r.1 → r.1 < s + j → idx r ∈ I)) ∧ idx p ∉ I) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨fun r hr ↦ ?_, fun r hr1 hr2 ↦ ?_⟩, ?_⟩
          · have hrq : r ≠ q₀ := fun h ↦ by subst h; exact Nat.lt_irrefl s hr
            have hrp : r ≠ p := fun h ↦ by subst h; change s + j < s at hr; omega
            simpa [σ, Equiv.swap_apply_of_ne_of_ne hrq hrp] using h1 r (by omega)
          · by_cases hrq : r = q₀
            · subst hrq
              have hp1 : s + 1 ≤ p.1 := by change s < s + j at hr2; dsimp [p]; omega
              have hp2 : p.1 < s + 1 + j := by dsimp [p]; omega
              simpa [σ, Equiv.swap_apply_right] using h2 p hp1 hp2
            · have hrp : r ≠ p := fun h ↦ by subst h; exact Nat.lt_irrefl (s + j) hr2
              have hrs : s + 1 ≤ r.1 := by
                have hne : r.1 ≠ s := fun h ↦ hrq (Fin.ext h)
                omega
              simpa [σ, Equiv.swap_apply_of_ne_of_ne hrq hrp] using h2 r hrs (by omega)
          · have hq0 : q₀.1 < s + 1 := by dsimp [q₀]; omega
            simpa [σ, Equiv.swap_apply_left] using h1 q₀ hq0
        · rintro ⟨⟨h1, h2⟩, hp⟩
          refine ⟨fun r hr ↦ ?_, fun r hr1 hr2 ↦ ?_⟩
          · by_cases hrq : r = q₀
            · subst hrq; simpa [σ] using hp
            · have hrs : r.1 < s := by
                have hne : r.1 ≠ s := fun h ↦ hrq (Fin.ext h)
                omega
              have hrp : r ≠ p := fun h ↦ by subst h; change s + j < s at hrs; omega
              simpa [σ, Equiv.swap_apply_of_ne_of_ne hrq hrp] using h1 r hrs
          · by_cases hrp : r = p
            · subst hrp
              have hq2 : q₀.1 < s + j := by change s + 1 ≤ s + j at hr1; dsimp [q₀]; omega
              simpa [σ] using h2 q₀ (le_refl s) hq2
            · have hrq : r ≠ q₀ := fun h ↦ by subst h; change s + 1 ≤ s at hr1; omega
              have hrsj : r.1 < s + j := by
                have hne : r.1 ≠ s + j := fun h ↦ hrp (Fin.ext h)
                omega
              simpa [σ, Equiv.swap_apply_of_ne_of_ne hrq hrp] using h2 r (by omega) hrsj
      exact if_congr hcond rfl rfl
    rw [hsplit, hswap, ih s (by omega), ih (s + 1) (by omega)]
    rw [Finset.sum_range_succ' (n := j), Finset.sum_range_succ (n := j),
      Finset.sum_range_succ' (n := j + 1), Finset.sum_range_succ (n := j)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero,
      Nat.choose_self]
    have hlast : (-1 : ℝ) ^ (j + 1) * 1 * sliceSum A I (s + (j + 1)) x =
        -((-1 : ℝ) ^ j * 1 * sliceSum A I (s + 1 + j) x) := by
      rw [pow_succ (-1 : ℝ), show s + 1 + j = s + (j + 1) by omega]
      ring
    have hcomb : (∑ l ∈ Finset.range j,
          (-1 : ℝ) ^ (l + 1) * ((j.choose (l + 1) : ℕ) : ℝ) * sliceSum A I (s + (l + 1)) x) -
        (∑ l ∈ Finset.range j,
          (-1 : ℝ) ^ l * ((j.choose l : ℕ) : ℝ) * sliceSum A I (s + 1 + l) x) =
        ∑ l ∈ Finset.range j,
          (-1 : ℝ) ^ (l + 1) * (((j + 1).choose (l + 1) : ℕ) : ℝ) *
            sliceSum A I (s + (l + 1)) x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Nat.choose_succ_succ j l, Nat.cast_add, pow_succ (-1 : ℝ),
        show s + 1 + l = s + (l + 1) by omega]
      ring
    linarith [hcomb, hlast]

/-- For any symmetric tensor `A` (`2 ≤ k`), vector `x` satisfying
`A.contract x = lam • powVec (k - 1) x`, and `I : Finset V`,
`(A - A_I) x^k = k * lam * (∑_{i ∉ I} x_i^k) + interlacingRemainder A I x`. -/
theorem eval_sub_zeroOutside_eq [DecidableEq V] (hk : 2 ≤ k) {A : Hypermatrix k V ℝ}
    (hA : A.IsSymmetric) {lam : ℝ} {x : V → ℝ}
    (hcontract : A.contract x = lam • Hypermatrix.powVec (k - 1) x) (I : Finset V) :
    (A - zeroOutside A I).eval x =
      (k : ℝ) * lam * (∑ i ∈ Finset.univ \ I, x i ^ k) + interlacingRemainder A I x := by
  have hpart : (A - zeroOutside A I).eval x =
      ∑ j ∈ Finset.range k, mixedSliceSum A I 1 j x := by
    have hfirst : (A - zeroOutside A I).eval x =
        ∑ j : Fin k,
          ∑ idx : Fin k → V,
            if (∀ r : Fin k, r.1 < j.1 → idx r ∈ I) ∧ idx j ∉ I
            then A idx * ∏ q : Fin k, x (idx q) else 0 := by
      rw [Hypermatrix.eval_def, Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp only [Pi.sub_apply, zeroOutside_apply]
      by_cases hall : ∀ r : Fin k, idx r ∈ I
      · rw [ite_eq_left hall, sub_self, zero_mul]
        symm
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hj ↦ hj.2 (hall j)
      · have hex_nat : ∃ n : ℕ, ∃ hn : n < k, idx ⟨n, hn⟩ ∉ I := by
          by_contra h
          push Not at h
          exact hall fun r ↦ h r.1 r.2
        let n₀ : ℕ := Nat.find hex_nat
        obtain ⟨hn₀, hspec⟩ := Nat.find_spec hex_nat
        let j₀ : Fin k := ⟨n₀, hn₀⟩
        have hj₀_min : ∀ r : Fin k, r.1 < j₀.1 → idx r ∈ I := fun r hr ↦ by
          by_contra hnot
          exact Nat.find_min hex_nat hr ⟨r.2, hnot⟩
        rw [ite_eq_right hall, sub_zero, Finset.sum_eq_single j₀]
        · exact (ite_eq_left ⟨hj₀_min, hspec⟩).symm
        · intro j _ hne
          refine ite_eq_right ?_
          rintro ⟨hj_min, hj_out⟩
          rcases lt_trichotomy j.1 j₀.1 with hlt | hEq | hgt
          · exact hj_out (hj₀_min j hlt)
          · exact hne (Fin.ext hEq)
          · exact hspec (hj_min j₀ hgt)
        · exact fun h ↦ absurd (Finset.mem_univ j₀) h
    rw [hfirst]
    refine Finset.sum_bij (fun (j : Fin k) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_range.mpr j.2)
      (fun j₁ _ j₂ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
      (fun jFin _ ↦ ?_)
    rw [mixedSliceSum_apply]
    let zFin : Fin k := ⟨0, by omega⟩
    let σ : Equiv.Perm (Fin k) := Equiv.swap zFin jFin
    symm
    rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl V))]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    change (if (∀ r : Fin k, r.1 < 1 → idx (σ r) ∉ I) ∧
        (∀ r : Fin k, 1 ≤ r.1 → r.1 < 1 + jFin.1 → idx (σ r) ∈ I)
      then A (idx ∘ σ) * ∏ q : Fin k, x (idx (σ q)) else 0) = _
    have hprod : (∏ q : Fin k, x (idx (σ q))) = ∏ q : Fin k, x (idx q) :=
      Equiv.prod_comp σ (fun q ↦ x (idx q))
    rw [hA σ idx, hprod]
    have hcond : ((∀ r : Fin k, r.1 < 1 → idx (σ r) ∉ I) ∧
        (∀ r : Fin k, 1 ≤ r.1 → r.1 < 1 + jFin.1 → idx (σ r) ∈ I)) ↔
        ((∀ r : Fin k, r.1 < jFin.1 → idx r ∈ I) ∧ idx jFin ∉ I) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun r hr ↦ ?_, ?_⟩
        · by_cases hr0 : r = zFin
          · subst hr0
            have hj1 : 1 ≤ jFin.1 := by dsimp [zFin] at hr; omega
            have hj2 : jFin.1 < 1 + jFin.1 := by omega
            simpa [σ] using h2 jFin hj1 hj2
          · have hrj : r ≠ jFin := fun h ↦ by subst h; exact Nat.lt_irrefl _ hr
            have hr1 : 1 ≤ r.1 := by
              have hne : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
              omega
            simpa [σ, Equiv.swap_apply_of_ne_of_ne hr0 hrj] using h2 r hr1 (by omega)
        · have hz1 : zFin.1 < 1 := Nat.zero_lt_one
          simpa [σ] using h1 zFin hz1
      · rintro ⟨hmin, hj_out⟩
        refine ⟨fun r hr ↦ ?_, fun r hr1 hr2 ↦ ?_⟩
        · have hrz : r = zFin := Fin.ext (Nat.lt_one_iff.mp hr)
          subst hrz; simpa [σ] using hj_out
        · by_cases hrj : r = jFin
          · rw [hrj] at hr1 ⊢
            have hzlt : zFin.1 < jFin.1 := Nat.lt_of_lt_of_le Nat.zero_lt_one hr1
            simpa [σ] using hmin zFin hzlt
          · have hr0 : r ≠ zFin := fun h ↦ by subst h; change 1 ≤ 0 at hr1; omega
            have hlt : r.1 < jFin.1 := by
              have hne : r.1 ≠ jFin.1 := fun h ↦ hrj (Fin.ext h)
              omega
            simpa [σ, Equiv.swap_apply_of_ne_of_ne hr0 hrj] using hmin r hlt
    exact if_congr hcond rfl rfl
  have hexpand : ∑ j ∈ Finset.range k, mixedSliceSum A I 1 j x =
      (k : ℝ) * sliceSum A I 1 x + interlacingRemainder A I x := by
    have hstep : ∀ j ∈ Finset.range k,
        mixedSliceSum A I 1 j x =
          sliceSum A I 1 x +
            ∑ l ∈ Finset.Icc 1 j,
              (-1 : ℝ) ^ l * (j.choose l : ℝ) * sliceSum A I (l + 1) x := fun j hjr ↦ by
      have hj : j < k := Finset.mem_range.mp hjr
      rw [mixedSliceSum_eq_alternating_sliceSum hA I 1 j (by omega) x,
        Finset.sum_range_succ' (n := j)]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_bij (s := Finset.range j) (t := Finset.Icc 1 j)
        (fun l _ ↦ l + 1)
        (fun l hl ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hl; omega⟩)
        (fun l₁ _ l₂ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
          by have := Finset.mem_Icc.mp hm; omega⟩)
        (fun l _ ↦ by rw [show 1 + (l + 1) = l + 1 + 1 by omega])
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    congr 1
    have hswap_sum :
        (∑ j ∈ Finset.range k, ∑ l ∈ Finset.Icc 1 j,
            (-1 : ℝ) ^ l * (j.choose l : ℝ) * sliceSum A I (l + 1) x) =
          ∑ l ∈ Finset.Icc 1 (k - 1),
            (∑ j ∈ Finset.Icc l (k - 1), (j.choose l : ℝ)) *
              ((-1 : ℝ) ^ l * sliceSum A I (l + 1) x) := by
      calc (∑ j ∈ Finset.range k, ∑ l ∈ Finset.Icc 1 j,
              (-1 : ℝ) ^ l * (j.choose l : ℝ) * sliceSum A I (l + 1) x)
          = ∑ j ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc 1 j,
              (-1 : ℝ) ^ l * (j.choose l : ℝ) * sliceSum A I (l + 1) x := by
            rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]
            simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, zero_add]
            have hIco : Finset.Ico 1 k = Finset.Icc 1 (k - 1) := by
              ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
            rw [hIco]
        _ = ∑ j ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc 1 (k - 1),
              if l ≤ j then (-1 : ℝ) ^ l * (j.choose l : ℝ) * sliceSum A I (l + 1) x else 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hsub : Finset.Icc 1 j = (Finset.Icc 1 (k - 1)).filter (· ≤ j) := by
              ext l; simp only [Finset.mem_Icc, Finset.mem_filter]
              have := Finset.mem_Icc.mp hj; omega
            rw [hsub, Finset.sum_filter]
        _ = ∑ l ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - 1),
              if l ≤ j then (-1 : ℝ) ^ l * (j.choose l : ℝ) * sliceSum A I (l + 1) x else 0 :=
            Finset.sum_comm
        _ = ∑ l ∈ Finset.Icc 1 (k - 1),
              (∑ j ∈ Finset.Icc l (k - 1), (j.choose l : ℝ)) *
                ((-1 : ℝ) ^ l * sliceSum A I (l + 1) x) := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hsub : Finset.Icc l (k - 1) = (Finset.Icc 1 (k - 1)).filter (l ≤ ·) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_filter]
              have := Finset.mem_Icc.mp hl; omega
            rw [← Finset.sum_filter, ← hsub, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap_sum, interlacingRemainder_def]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_bds := Finset.mem_Icc.mp hl
    have hchoose : (∑ j ∈ Finset.Icc l (k - 1), (j.choose l : ℝ)) = (k.choose (l + 1) : ℝ) := by
      norm_cast
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using sum_Icc_choose hl_bds.2
    rw [hchoose]
    ring
  have hslice1 : sliceSum A I 1 x = lam * ∑ i ∈ Finset.univ \ I, x i ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    rw [sliceSum_apply, ← Equiv.sum_comp Hypermatrix.equivCons, Fintype.sum_prod_type]
    have hinner : ∀ i : V,
        (∑ tail : Fin m → V,
          if ∀ r : Fin (m + 1), r.1 < 1 → Hypermatrix.equivCons (i, tail) r ∉ I
          then A (Hypermatrix.equivCons (i, tail)) * ∏ q : Fin (m + 1),
            x (Hypermatrix.equivCons (i, tail) q)
          else 0) =
        if i ∉ I then x i * A.contract x i else 0 := fun i ↦ by
      by_cases hi : i ∉ I
      · rw [ite_eq_left hi, Hypermatrix.contract_apply_succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun tail _ ↦ ?_
        have hall : ∀ r : Fin (m + 1), r.1 < 1 → Hypermatrix.equivCons (i, tail) r ∉ I := by
          intro r hr
          have hr0 : r = 0 := Fin.ext (Nat.lt_one_iff.mp hr)
          subst hr0
          simpa [Hypermatrix.equivCons_apply, Hypermatrix.consIdx_def] using hi
        rw [ite_eq_left hall]
        rw [Hypermatrix.equivCons_apply, Hypermatrix.consIdx_def, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun tail _ ↦ ite_eq_right fun hall ↦ hi ?_
        have h0lt : (0 : Fin (m + 1)).1 < 1 := Nat.zero_lt_one
        simpa [Hypermatrix.equivCons_apply, Hypermatrix.consIdx_def] using hall 0 h0lt
    simp_rw [hinner, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : V ↦ i ∉ I) = Finset.univ \ I := by
      ext i; simp
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc := congrFun hcontract i
    simp only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hc
    rw [hc, pow_succ]
    ring
  rw [hpart, hexpand, hslice1]
  ring

/-- For any symmetric tensor `A` (`2 ≤ k`), eigenpair `(lam, x)` with `∑ i, x i ^ k = 1`, and
`I : Finset V`,
`A_I x^k = lam * (1 - k * ∑_{i ∉ I} x_i^k) - interlacingRemainder A I x`. -/
theorem eval_zeroOutside_eq_of_isEigenvector [DecidableEq V] (hk : 2 ≤ k) {A : Hypermatrix k V ℝ}
    (hA : A.IsSymmetric) {lam : ℝ} {x : V → ℝ} (hx : A.IsEigenvector lam x)
    (hsum : ∑ i : V, x i ^ k = 1) (I : Finset V) :
    (zeroOutside A I).eval x =
      lam * (1 - (k : ℝ) * ∑ i ∈ Finset.univ \ I, x i ^ k) - interlacingRemainder A I x := by
  have heval : A.eval x = lam := by
    rw [hx.eval_eq (by omega), hsum, mul_one]
  have hsub := Hypermatrix.eval_sub A (zeroOutside A I) x
  have hrem := eval_sub_zeroOutside_eq hk hA hx.2 I
  linarith

omit [Fintype V] in
private lemma injective_of_card_image_univ [DecidableEq V] {idx : Fin k → V}
    (hcard : #(Finset.univ.image idx) = k) : Function.Injective idx := by
  intro r₁ r₂ hEq
  by_contra hne
  have hsub : Finset.univ.image idx ⊆ (Finset.univ.erase r₂).image idx := by
    intro v hv
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
    by_cases hr : r = r₂
    · subst hr
      exact hEq ▸ Finset.mem_image_of_mem idx
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₁⟩)
    · exact Finset.mem_image_of_mem idx (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
  have hle1 := Finset.card_le_card hsub
  have hle2 : #((Finset.univ.erase r₂).image idx) ≤ #(Finset.univ.erase r₂) :=
    Finset.card_image_le
  have herase : #(Finset.univ.erase r₂) = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r₂), Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < k := Nat.zero_lt_of_lt r₁.2
  omega

omit [Fintype V] in
private lemma adjTensor_apply_of_mem {G : TauCeti.UniformHypergraph k V} {idx : Fin k → V}
    (h : Set.range idx ∈ E(G.toHypergraph)) :
    adjTensor G idx = 1 / ((k - 1).factorial : ℝ) := by
  rw [adjTensor_apply]
  classical exact ite_eq_left h

omit [Fintype V] in
private lemma adjTensor_apply_of_notMem {G : TauCeti.UniformHypergraph k V} {idx : Fin k → V}
    (h : Set.range idx ∉ E(G.toHypergraph)) :
    adjTensor G idx = 0 := by
  rw [adjTensor_apply]
  classical exact ite_eq_right h

/-- For any `k`-uniform hypergraph `G` (`2 ≤ k`), deleted vertex subset `I : Finset V`, and vector
`x : V → ℝ`,
`-interlacingRemainder (adjTensor G) (Finset.univ \ I) x =
  k * ∑_{l = 2}^k ∑_{e ∈ E(G), |e ∩ I| = l} (l - 1) * x^e`. -/
theorem neg_interlacingRemainder_adjTensor [DecidableEq V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) (I : Finset V) (x : V → ℝ) :
    -interlacingRemainder (adjTensor G) (Finset.univ \ I) x =
      (k : ℝ) * ∑ l ∈ Finset.Icc 2 k,
        ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = l),
          ((l : ℝ) - 1) * edgeMonomial x e := by
  have hslice : ∀ t : ℕ, t ≤ k →
      (k.choose t : ℝ) * sliceSum (adjTensor G) (Finset.univ \ I) t x =
        (k : ℝ) * ∑ e ∈ G.edges, ((#(e ∩ I)).choose t : ℝ) * edgeMonomial x e := by
    intro t htk
    rw [sliceSum_apply]
    have hterm : ∀ idx : Fin k → V,
        (if ∀ r : Fin k, r.1 < t → idx r ∉ Finset.univ \ I
          then adjTensor G idx * ∏ q : Fin k, x (idx q) else 0) =
        ∑ e ∈ G.edges,
          if Finset.univ.image idx = e ∧ ∀ r : Fin k, r.1 < t → idx r ∈ I
          then (1 / ((k - 1).factorial : ℝ)) * edgeMonomial x e else 0 := fun idx ↦ by
      have heqv_I : (∀ r : Fin k, r.1 < t → idx r ∉ Finset.univ \ I) ↔
          ∀ r : Fin k, r.1 < t → idx r ∈ I := by
        simp [Finset.mem_sdiff]
      rw [if_congr heqv_I rfl rfl]
      have hmem_iff : Set.range idx ∈ E(G.toHypergraph) ↔ Finset.univ.image idx ∈ G.edges := by
        rw [← TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]
        simp
      by_cases hedge : Finset.univ.image idx ∈ G.edges
      · have hrange : Set.range idx ∈ E(G.toHypergraph) := hmem_iff.mpr hedge
        have hinj : Function.Injective idx :=
          injective_of_card_image_univ (G.edge_card _ hedge)
        have hprod : (∏ q : Fin k, x (idx q)) = edgeMonomial x (Finset.univ.image idx) := by
          rw [edgeMonomial_apply, Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]
        rw [adjTensor_apply_of_mem hrange, Finset.sum_eq_single (Finset.univ.image idx)]
        · by_cases ht_in : ∀ r : Fin k, r.1 < t → idx r ∈ I
          · rw [ite_eq_left ht_in, ite_eq_left ⟨rfl, ht_in⟩, hprod]
          · rw [ite_eq_right ht_in, ite_eq_right (fun h ↦ ht_in h.2)]
        · intro e _ hne
          exact ite_eq_right (fun h ↦ hne h.1.symm)
        · exact fun h ↦ absurd hedge h
      · have hrange : Set.range idx ∉ E(G.toHypergraph) := mt hmem_iff.mp hedge
        rw [adjTensor_apply_of_notMem hrange, zero_mul, ite_self, eq_comm]
        exact Finset.sum_eq_zero fun e he ↦
          ite_eq_right fun (h : Finset.univ.image idx = e ∧ ∀ r : Fin k, r.1 < t → idx r ∈ I) ↦
            hedge (h.1 ▸ he)
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he_card : #e = k := G.edge_card e he
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    set F := Finset.univ.filter (fun idx : Fin k → V ↦
      Finset.univ.image idx = e ∧ ∀ r : Fin k, r.1 < t → idx r ∈ I)
    have hcount : #F = (#(e ∩ I)).choose t * (t.factorial * (k - t).factorial) := by
      let S_first : Finset (Fin k) := Finset.univ.filter (fun r : Fin k ↦ r.1 < t)
      have hS_first : #S_first = t := by
        have hbij : S_first = (Finset.range t).attach.map
            ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) htk⟩,
              fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
          ext r; simp only [S_first, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hr ↦ ⟨r.1, hr, rfl⟩, fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ha⟩
        rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
      let S_rest : Finset (Fin k) := Finset.univ \ S_first
      have hS_rest : #S_rest = k - t := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hS_first]
      have hpartF : #F = ∑ T ∈ (e ∩ I).powersetCard t,
          #(F.filter (fun idx ↦ S_first.image idx = T)) := by
        refine Finset.card_eq_sum_card_fiberwise
          (f := fun idx ↦ S_first.image idx) (t := (e ∩ I).powersetCard t) fun idx hidx ↦ ?_
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hidx)).2 with ⟨himg, hfirst⟩
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        have hinj : Function.Injective idx :=
          injective_of_card_image_univ ((congrArg Finset.card himg).trans he_card)
        refine ⟨fun v hv ↦ ?_, ?_⟩
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_inter.mpr ⟨himg ▸ Finset.mem_image_of_mem idx (Finset.mem_univ r),
            hfirst r (Finset.mem_filter.mp hr).2⟩
        · rw [Finset.card_image_of_injective _ hinj, hS_first]
      rw [hpartF]
      have hfiber : ∀ T ∈ (e ∩ I).powersetCard t,
          #(F.filter (fun idx ↦ S_first.image idx = T)) = t.factorial * (k - t).factorial := by
        intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTeI, hTcard⟩
        have hTe : T ⊆ e := hTeI.trans Finset.inter_subset_left
        have hrest_card : #(e \ T) = k - t := by
          rw [Finset.card_sdiff_of_subset hTe, he_card, hTcard]
        let e₁ : S_first ≃ Fin t := Fintype.equivOfCardEq (by simp [hS_first])
        let e₂ : T ≃ Fin t := Fintype.equivOfCardEq (by simp [hTcard])
        let f₁ : S_rest ≃ Fin (k - t) := Fintype.equivOfCardEq (by simp [hS_rest])
        let f₂ : ↥(e \ T) ≃ Fin (k - t) :=
          Fintype.equivOfCardEq (by rw [Fintype.card_coe, hrest_card, Fintype.card_fin])
        let bijMap : Equiv.Perm (Fin t) × Equiv.Perm (Fin (k - t)) → (Fin k → V) :=
          fun p r ↦
            if hr : r ∈ S_first then (e₂.symm (p.1 (e₁ ⟨r, hr⟩))).1
            else (f₂.symm (p.2 (f₁ ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩⟩))).1
        have hbij_card : #(F.filter (fun idx ↦ S_first.image idx = T)) =
            Fintype.card (Equiv.Perm (Fin t) × Equiv.Perm (Fin (k - t))) := by
          rw [← Finset.card_univ]
          symm
          refine Finset.card_bij (fun p _ ↦ bijMap p) (fun p _ ↦ ?_)
            (fun p₁ _ p₂ _ hEq ↦ ?_) (fun idx hidx ↦ ?_)
          · rcases p with ⟨σ, τ⟩
            have himg1 : S_first.image (bijMap (σ, τ)) = T := by
              ext v; simp only [Finset.mem_image, bijMap]
              constructor
              · rintro ⟨r, hr, rfl⟩; rw [dite_eq_left hr]; exact (e₂.symm _).2
              · intro hvT
                let rSub := e₁.symm (σ.symm (e₂ ⟨v, hvT⟩))
                exact ⟨rSub.1, rSub.2, by simp [rSub]⟩
            have himg2 : S_rest.image (bijMap (σ, τ)) = e \ T := by
              ext v; simp only [Finset.mem_image, bijMap]
              constructor
              · rintro ⟨r, hr, rfl⟩
                have hrn : r ∉ S_first := (Finset.mem_sdiff.mp hr).2
                rw [dite_eq_right hrn]; exact (f₂.symm _).2
              · intro hv
                let rSub := f₁.symm (τ.symm (f₂ ⟨v, hv⟩))
                have hrn : rSub.1 ∉ S_first := (Finset.mem_sdiff.mp rSub.2).2
                exact ⟨rSub.1, rSub.2, by simp [rSub, dite_eq_right hrn]⟩
            have huniv : Finset.univ.image (bijMap (σ, τ)) = e := by
              have hu : (Finset.univ : Finset (Fin k)) = S_first ∪ S_rest := by
                ext r; simp [S_rest]
              rw [hu, Finset.image_union, himg1, himg2, Finset.union_sdiff_of_subset hTe]
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv, ?_⟩, himg1⟩
            intro r hr
            have hrS : r ∈ S_first := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
            have hvT : bijMap (σ, τ) r ∈ T := himg1 ▸ Finset.mem_image_of_mem _ hrS
            exact (Finset.mem_inter.mp (hTeI hvT)).2
          · rcases p₁ with ⟨σ₁, τ₁⟩
            rcases p₂ with ⟨σ₂, τ₂⟩
            apply Prod.ext
            · apply Equiv.ext; intro i
              let r := e₁.symm i
              have hr := congrFun hEq r.1
              simp only [bijMap, dite_eq_left r.2, Subtype.coe_eta] at hr
              have hsub := e₂.symm.injective (Subtype.ext hr)
              rwa [show e₁ r = i from e₁.apply_symm_apply i] at hsub
            · apply Equiv.ext; intro j
              let r := f₁.symm j
              have hrn : r.1 ∉ S_first := (Finset.mem_sdiff.mp r.2).2
              have hr := congrFun hEq r.1
              simp only [bijMap, dite_eq_right hrn, Subtype.eta] at hr
              have hsub := f₂.symm.injective (Subtype.ext hr)
              rwa [show f₁ r = j from f₁.apply_symm_apply j] at hsub
          · rcases Finset.mem_filter.mp hidx with ⟨hF, himg1⟩
            rcases (Finset.mem_filter.mp hF).2 with ⟨huniv, _⟩
            have hinj : Function.Injective idx :=
              injective_of_card_image_univ ((congrArg Finset.card huniv).trans he_card)
            have himg2 : S_rest.image idx = e \ T := by
              ext v
              simp only [Finset.mem_image, Finset.mem_sdiff]
              constructor
              · rintro ⟨r, hr, rfl⟩
                refine ⟨huniv ▸ Finset.mem_image_of_mem idx (Finset.mem_univ r), ?_⟩
                rw [← himg1, Finset.mem_image]
                rintro ⟨r', hr', hEq⟩
                exact (Finset.mem_sdiff.mp hr).2 (hinj hEq ▸ hr')
              · rintro ⟨hve, hvT⟩
                obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (huniv.symm ▸ hve)
                have hrn : r ∉ S_first := fun hrS ↦ hvT (himg1 ▸ Finset.mem_image_of_mem idx hrS)
                exact ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrn⟩, rfl⟩
            let g₁ : Fin t → Fin t := fun i ↦
              e₂ ⟨idx (e₁.symm i).1, himg1 ▸ Finset.mem_image_of_mem idx (e₁.symm i).2⟩
            have hg₁ : Function.Injective g₁ := fun i₁ i₂ h ↦ by
              have hsub := e₂.injective h
              have hr := hinj (congrArg Subtype.val hsub)
              exact e₁.symm.injective (Subtype.ext hr)
            let σ : Equiv.Perm (Fin t) :=
              Equiv.ofBijective g₁ (Finite.injective_iff_bijective.mp hg₁)
            let g₂ : Fin (k - t) → Fin (k - t) := fun j ↦
              f₂ ⟨idx (f₁.symm j).1, himg2 ▸ Finset.mem_image_of_mem idx (f₁.symm j).2⟩
            have hg₂ : Function.Injective g₂ := fun j₁ j₂ h ↦ by
              have hsub := f₂.injective h
              have hr := hinj (congrArg Subtype.val hsub)
              exact f₁.symm.injective (Subtype.ext hr)
            let τ : Equiv.Perm (Fin (k - t)) :=
              Equiv.ofBijective g₂ (Finite.injective_iff_bijective.mp hg₂)
            refine ⟨(σ, τ), Finset.mem_univ _, funext fun r ↦ ?_⟩
            by_cases hr : r ∈ S_first
            · simp [bijMap, dite_eq_left hr, σ, g₁]
            · simp [bijMap, dite_eq_right hr, τ, g₂]
        rw [hbij_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
          Fintype.card_fin]
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    rw [hcount]
    have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hbin : k.choose t * (t.factorial * (k - t).factorial) = k * (k - 1).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial htk
      rw [mul_assoc] at h1
      rw [h1]
      cases k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hbinR : (k.choose t : ℝ) * ((t.factorial : ℝ) * ((k - t).factorial : ℝ)) =
        (k : ℝ) * ((k - 1).factorial : ℝ) := by exact_mod_cast hbin
    push_cast
    calc (k.choose t : ℝ) *
          ((((#(e ∩ I)).choose t : ℝ) * ((t.factorial : ℝ) * ((k - t).factorial : ℝ))) *
            (1 / ((k - 1).factorial : ℝ) * edgeMonomial x e))
        = ((#(e ∩ I)).choose t : ℝ) *
            ((k.choose t : ℝ) * ((t.factorial : ℝ) * ((k - t).factorial : ℝ))) *
            (1 / ((k - 1).factorial : ℝ)) * edgeMonomial x e := by ring
      _ = ((#(e ∩ I)).choose t : ℝ) * ((k : ℝ) * ((k - 1).factorial : ℝ)) *
            (1 / ((k - 1).factorial : ℝ)) * edgeMonomial x e := by rw [hbinR]
      _ = (k : ℝ) * (((#(e ∩ I)).choose t : ℝ) * edgeMonomial x e) := by
          field_simp [hfac_ne]
  rw [interlacingRemainder_def, ← Finset.sum_neg_distrib]
  have hterms : ∀ j ∈ Finset.Icc 1 (k - 1),
      -((-1 : ℝ) ^ j * (k.choose (j + 1) : ℝ) *
          sliceSum (adjTensor G) (Finset.univ \ I) (j + 1) x) =
        ∑ e ∈ G.edges,
          (k : ℝ) * ((-1 : ℝ) ^ (j + 1) * ((#(e ∩ I)).choose (j + 1) : ℝ)) * edgeMonomial x e := by
    intro j hj
    have hj_bds := Finset.mem_Icc.mp hj
    rw [mul_assoc, hslice (j + 1) (by omega), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [pow_succ (-1 : ℝ)]
    ring
  rw [Finset.sum_congr rfl hterms, Finset.sum_comm]
  have halt : ∀ l : ℕ, l ≤ k →
      (∑ j ∈ Finset.Icc 1 (k - 1), (-1 : ℝ) ^ (j + 1) * (l.choose (j + 1) : ℝ)) =
        if 2 ≤ l then (l : ℝ) - 1 else 0 := by
    intro l hlk
    have hreindex : (∑ j ∈ Finset.Icc 1 (k - 1), (-1 : ℝ) ^ (j + 1) * (l.choose (j + 1) : ℝ)) =
        ∑ t ∈ Finset.Icc 2 k, (-1 : ℝ) ^ t * (l.choose t : ℝ) :=
      Finset.sum_bij (s := Finset.Icc 1 (k - 1)) (t := Finset.Icc 2 k) (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun j₁ _ j₂ _ h ↦ by omega)
        (fun t ht ↦ ⟨t - 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp ht; omega,
          by have := Finset.mem_Icc.mp ht; omega⟩, by have := Finset.mem_Icc.mp ht; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hreindex]
    by_cases hl2 : 2 ≤ l
    · rw [ite_eq_left hl2]
      have htrunc : (∑ t ∈ Finset.Icc 2 k, (-1 : ℝ) ^ t * (l.choose t : ℝ)) =
          ∑ t ∈ Finset.Icc 2 l, (-1 : ℝ) ^ t * (l.choose t : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hlk) fun t ht hnot ↦ ?_
        have hlt : l < t := by
          have := Finset.mem_Icc.mp ht
          rw [Finset.mem_Icc] at hnot; omega
        simp [Nat.choose_eq_zero_of_lt hlt]
      rw [htrunc]
      have hzero : ((-1 : ℝ) + 1) ^ l = 0 := by
        rw [neg_add_cancel, zero_pow (by omega : l ≠ 0)]
      rw [add_pow] at hzero
      have hsplit : Finset.range (l + 1) = {0, 1} ∪ Finset.Icc 2 l := by
        ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 l) := by
        simp [Finset.disjoint_left]
      rw [hsplit, Finset.sum_union hdisj] at hzero
      simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, one_pow, mul_one,
        Nat.choose_zero_right, Nat.cast_one, pow_one, Nat.choose_one_right] at hzero
      have hsimp : (∑ x ∈ Finset.Icc 2 l, (-1 : ℝ) ^ x * 1 ^ (l - x) * (l.choose x : ℝ)) =
          ∑ t ∈ Finset.Icc 2 l, (-1 : ℝ) ^ t * (l.choose t : ℝ) :=
        Finset.sum_congr rfl fun t _ ↦ by simp
      linarith
    · rw [ite_eq_right hl2]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hlt : l < t := by have := Finset.mem_Icc.mp ht; omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  have hedge_sum : (∑ e ∈ G.edges, ∑ j ∈ Finset.Icc 1 (k - 1),
        (k : ℝ) * ((-1 : ℝ) ^ (j + 1) * ((#(e ∩ I)).choose (j + 1) : ℝ)) * edgeMonomial x e) =
      (k : ℝ) * ∑ e ∈ G.edges,
        (if 2 ≤ #(e ∩ I) then ((#(e ∩ I) : ℝ) - 1) * edgeMonomial x e else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hlk : #(e ∩ I) ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans (G.edge_card e he).le
    calc (∑ j ∈ Finset.Icc 1 (k - 1),
            (k : ℝ) * ((-1 : ℝ) ^ (j + 1) * ((#(e ∩ I)).choose (j + 1) : ℝ)) *
              edgeMonomial x e)
        = (k : ℝ) * ((∑ j ∈ Finset.Icc 1 (k - 1),
            (-1 : ℝ) ^ (j + 1) * ((#(e ∩ I)).choose (j + 1) : ℝ)) * edgeMonomial x e) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (k : ℝ) * (if 2 ≤ #(e ∩ I) then ((#(e ∩ I) : ℝ) - 1) * edgeMonomial x e else 0) := by
          rw [halt _ hlk]
          split_ifs <;> ring
  rw [hedge_sum]
  congr 1
  rw [← Finset.sum_filter]
  have hinner_eq : ∀ l ∈ Finset.Icc 2 k,
      (∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = l), ((l : ℝ) - 1) * edgeMonomial x e) =
        ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = l),
          ((#(e ∩ I) : ℝ) - 1) * edgeMonomial x e := fun l _ ↦
    Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
  symm
  rw [Finset.sum_congr rfl hinner_eq, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    refine ⟨fun ⟨l, hl, heG, hEq⟩ ↦ ⟨heG, hEq ▸ hl.1⟩, fun ⟨heG, h2⟩ ↦ ?_⟩
    exact ⟨#(e ∩ I), ⟨h2, (Finset.card_le_card Finset.inter_subset_left).trans
      (G.edge_card e heG).le⟩, heG, rfl⟩
  · intro l₁ _ l₂ _ hne
    exact Finset.disjoint_left.mpr fun e he₁ he₂ ↦
      hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)

end InclusionExclusion

/-! ### Section 2: Attainment and properties of `maxLeastEigenvectorCoord` -/

section LeastEigenvectorCoord

variable {k : ℕ} {V : Type*} [Fintype V]

/-- Negating a least eigenvector of an even-order tensor yields a least eigenvector. -/
theorem isLeastTensorEigenvector_neg (hk_even : Even k) (hk : 2 ≤ k) {A : Hypermatrix k V ℝ}
    {x : V → ℝ} (hx : IsLeastTensorEigenvector A x) :
    IsLeastTensorEigenvector A (-x) := by
  rcases (isLeastTensorEigenvector_iff A x).mp hx with ⟨hx_sph, hx_ne, hx_eq⟩
  have hodd : Odd (k - 1) := by
    rcases hk_even with ⟨m, rfl⟩
    refine ⟨m - 1, ?_⟩; omega
  rw [isLeastTensorEigenvector_iff]
  refine ⟨?_, neg_ne_zero.mpr hx_ne, ?_⟩
  · rw [mem_lpNormSphere_iff] at hx_sph ⊢
    simpa [abs_neg] using hx_sph
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    funext i
    have h1 := congrFun (A.contract_smul_right (Nat.succ_pos m) (-1 : ℝ) x) i
    rw [neg_one_smul] at h1
    simp only [Nat.succ_sub_one, Pi.smul_apply, smul_eq_mul] at h1
    have h2 := congrFun hx_eq i
    simp only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply,
      Pi.neg_apply] at h2 ⊢
    have hodd_m : Odd m := by simpa using hodd
    rw [h1, h2, hodd_m.neg_one_pow, hodd_m.neg_pow]
    ring

/-- Negating a least eigenvector of an even-order `k`-uniform hypergraph yields a least
eigenvector. -/
theorem isLeastEigenvector_neg (hk_even : Even k) (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {x : V → ℝ} (hx : IsLeastEigenvector G x) :
    IsLeastEigenvector G (-x) := by
  rw [isLeastEigenvector_def] at hx ⊢
  exact isLeastTensorEigenvector_neg hk_even hk hx

/-- For an even-order `k`-uniform hypergraph `G` (`2 ≤ k`, `[Nonempty V]`), the set of coordinates
of least eigenvectors is compact and nonempty, so `maxLeastEigenvectorCoord G` is attained by some
least eigenvector `x` and vertex `i : V`. -/
theorem exists_isLeastEigenvector_coord_eq_maxLeastEigenvectorCoord [Nonempty V]
    (hk_even : Even k) (hk : 2 ≤ k) (G : TauCeti.UniformHypergraph k V) :
    (∃ x : V → ℝ, IsLeastEigenvector G x ∧ ∃ i : V, x i = maxLeastEigenvectorCoord G) ∧
      (∀ x : V → ℝ, IsLeastEigenvector G x → ∀ i : V, |x i| ≤ maxLeastEigenvectorCoord G) ∧
      0 < maxLeastEigenvectorCoord G := by
  let S : Set (V → ℝ) := {x | IsLeastEigenvector G x}
  let e := Fintype.equivFin V
  have hcomp_sph : IsCompact (Hypermatrix.lpUnitSphere k V) := by
    have himg : Hypermatrix.lpUnitSphere k V =
        (fun y : Fin (Fintype.card V) → ℝ ↦ y ∘ e) ''
          CubicTensor.lpUnitSphere k (Fintype.card V) := by
      ext x
      simp only [Set.mem_image, CubicTensor.mem_lpUnitSphere_iff, Hypermatrix.mem_lpUnitSphere_iff]
      constructor
      · intro hx
        refine ⟨x ∘ e.symm, ?_, funext fun i ↦ by simp [e]⟩
        simpa using (Equiv.sum_comp e.symm (fun i : V ↦ x i ^ k)).trans hx
      · rintro ⟨y, hy, rfl⟩
        simpa using (Equiv.sum_comp e (fun j ↦ y j ^ k)).trans hy
    rw [himg]
    exact (CubicTensor.isCompact_lpUnitSphere hk_even (by omega) (Fintype.card V)).image
      (continuous_pi fun i ↦ continuous_apply (e i))
  have hS_eq : S = Hypermatrix.lpUnitSphere k V ∩
      (fun x : V → ℝ ↦ (adjTensor G).eval x) ⁻¹' {hypergraphMinHEigenvalue G} := by
    ext x
    simp only [S, Set.mem_ofPred_eq, isLeastEigenvector_iff,
      lpNormSphere_eq_lpUnitSphere_of_even (V := V) hk_even, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    refine and_congr_right fun hx_sph ↦ ?_
    have hx_ne : x ≠ 0 :=
      ne_zero_of_mem_lpNormSphere (by omega)
        ((lpNormSphere_eq_lpUnitSphere_of_even (V := V) hk_even).symm ▸ hx_sph)
    have hiff := (adjTensor G).eval_eq_minHEigenvalue_mul_sum_pow_iff hk_even hk
      (isSymmetric_adjTensor G) hx_ne
    rw [Hypermatrix.mem_lpUnitSphere_iff.mp hx_sph, mul_one,
      ← hypergraphMinHEigenvalue_eq_adjTensor] at hiff
    exact hiff.symm
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact hcomp_sph.inter_right
      (isClosed_singleton.preimage (Hypermatrix.continuous_eval (adjTensor G)))
  obtain ⟨⟨x₀, hx₀_sph, hx₀_eq⟩, _⟩ :=
    isLeast_eval_lpNormSphere hk_even hk (isSymmetric_adjTensor G)
  have hx₀_S : x₀ ∈ S := by
    rw [hS_eq]
    refine ⟨(lpNormSphere_eq_lpUnitSphere_of_even (V := V) hk_even) ▸ hx₀_sph, ?_⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff, hypergraphMinHEigenvalue_eq_adjTensor]
    exact hx₀_eq
  let T : Set ℝ := {t : ℝ | ∃ x : V → ℝ, IsLeastEigenvector G x ∧ ∃ i : V, x i = t}
  have hT_eq : T = ⋃ i : V, (fun x : V → ℝ ↦ x i) '' S := by
    ext t
    simp only [T, S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    exact ⟨fun ⟨x, hx, i, hxi⟩ ↦ ⟨i, x, hx, hxi⟩, fun ⟨i, x, hx, hxi⟩ ↦ ⟨x, hx, i, hxi⟩⟩
  have hT_compact : IsCompact T := by
    rw [hT_eq]
    exact isCompact_iUnion fun i ↦ hS_compact.image (continuous_apply i)
  have hT_nonempty : T.Nonempty :=
    ⟨x₀ (Classical.arbitrary V), x₀, hx₀_S, Classical.arbitrary V, rfl⟩
  have hmem : maxLeastEigenvectorCoord G ∈ T := by
    rw [maxLeastEigenvectorCoord_def]
    exact hT_compact.sSup_mem hT_nonempty
  have hbound : ∀ x : V → ℝ, IsLeastEigenvector G x → ∀ i : V,
      |x i| ≤ maxLeastEigenvectorCoord G := by
    intro x hx i
    rw [abs_le]
    have hpos : x i ≤ maxLeastEigenvectorCoord G := by
      rw [maxLeastEigenvectorCoord_def]
      exact le_csSup hT_compact.bddAbove ⟨x, hx, i, rfl⟩
    have hneg : (-x) i ≤ maxLeastEigenvectorCoord G := by
      rw [maxLeastEigenvectorCoord_def]
      exact le_csSup hT_compact.bddAbove ⟨-x, isLeastEigenvector_neg hk_even hk hx, i, rfl⟩
    simp only [Pi.neg_apply] at hneg
    exact ⟨by linarith, hpos⟩
  obtain ⟨x_att, hx_att, i_att, hi_att⟩ := hmem
  have hx_att_ne : x_att ≠ 0 := ((isLeastEigenvector_iff G x_att).mp hx_att).2.1
  obtain ⟨j₀, hj₀⟩ : ∃ j : V, x_att j ≠ 0 := by
    by_contra hall; push Not at hall; exact hx_att_ne (funext hall)
  have hpos_coord : 0 < maxLeastEigenvectorCoord G :=
    lt_of_lt_of_le (abs_pos.mpr hj₀) (hbound x_att hx_att j₀)
  exact ⟨⟨x_att, hx_att, i_att, hi_att⟩, hbound, hpos_coord⟩

end LeastEigenvectorCoord

end Papers.arxiv_2306_14244
