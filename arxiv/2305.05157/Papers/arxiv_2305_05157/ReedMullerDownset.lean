module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Langton, Netanel Raviv, "A Generalized
   Covering Algorithm for Chained Codes", arXiv:2305.05157 (v1),
   https://arxiv.org/abs/2305.05157. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05157.ReedMullerCompression

/-!
# Clements–Lindström Radix-Order Downset Compression (Theorem 11 Helper)

This module proves the Clements–Lindström radix-order downset compression theorem
(`radixDownset_weight_count_ge`) and the up-shadow cardinality lower bound
(`exists_compl_radixVal_le_of_upShadow`) used in **Theorem 11**
(`\label{theorem:RMqChainedMatrix}`, Langton & Raviv, `arXiv:2305.05157v1`, Section 4.1).

## Main declarations

* `radixDownset_weight_count_ge`: Among all downsets $S \subseteq \{0, \ldots, q - 1\}^m$ of
  cardinality $N$, `radixDownset q m N` maximizes the number of elements of coordinate-sum weight
  at least $W$.
* `radixVal_complExp_strictMono_rmExponentsList`, `exists_compl_radixVal_le_of_upShadow`: If
  $A \subseteq \mathrm{reducedExponentsLE}\, q\, r\, m$ has cardinality $s + 1$, then
  $1 + \mathrm{radix}_q(q - 1 - e^{(s)}) \le |\mathrm{UpShadow}(A)|$.

## Source correspondence

* `conference_101719.tex` (`arXiv:2305.05157v1`, Section 4.1,
  `\label{theorem:RMqChainedMatrix}`): `radixDownset_weight_count_ge`,
  `exists_compl_radixVal_le_of_upShadow`.
-/

public section

open Finset Function Matrix MvPolynomial Polynomial Set Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_05157

section ClementsLindstrom

private lemma insertNth_last_eq_snoc {m : ℕ} (b : ℕ) (y : Fin m → ℕ) :
    (Fin.last m).insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) b y = Fin.snoc y b := by
  ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp
  · have hlt : j.castSucc < Fin.last m := Fin.castSucc_lt_last j
    have hsa : (Fin.last m).succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt _ _ hlt
    rw [← hsa, Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) ↦ ℕ) (Fin.last m) b y j]
    simp

private lemma insertNth_lastCastSucc_snoc {m₀ : ℕ} (a b : ℕ) (y : Fin m₀ → ℕ) :
    (Fin.last m₀).castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) a (Fin.snoc y b) =
      Fin.snoc (Fin.snoc y a) b := by
  ext k
  refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun r ↦ ?_)) k
  · have hle : (Fin.last m₀).castSucc ≤ (Fin.last m₀).castSucc := le_rfl
    have hsa : (Fin.last m₀).castSucc.succAbove (Fin.last m₀) = Fin.last (m₀ + 1) := by
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      rfl
    rw [← hsa, Fin.insertNth_apply_succAbove (α := fun _ : Fin (m₀ + 2) ↦ ℕ)
      (Fin.last m₀).castSucc a (Fin.snoc y b) (Fin.last m₀)]
    simp
  · simp [Fin.insertNth_apply_same]
  · have hlt : r.castSucc.castSucc < (Fin.last m₀).castSucc :=
      Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last r)
    have hsa : (Fin.last m₀).castSucc.succAbove r.castSucc = r.castSucc.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ hlt
    rw [← hsa, Fin.insertNth_apply_succAbove (α := fun _ : Fin (m₀ + 2) ↦ ℕ)
      (Fin.last m₀).castSucc a (Fin.snoc y b) r.castSucc]
    simp

/-- **Clements–Lindström radix-order downset compression theorem**: among all downsets in
$\{0, \ldots, q - 1\}^m$ of cardinality $\#S$, `radixDownset q m (#S)` maximizes the number of
elements of coordinate-sum weight at least $W$. -/
theorem radixDownset_weight_count_ge (q : ℕ) :
    ∀ (m : ℕ) (S : Finset (Fin m → ℕ)), IsDownset q m S → ∀ W : ℕ,
      #(S.filter fun u ↦ W ≤ expWeight m u) ≤
        #((radixDownset q m (#S)).filter fun u ↦ W ≤ expWeight m u)
  | 0, S, hS, W => by
      by_cases h0 : S = ∅
      · subst h0; simp
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
        rcases hne with ⟨u₀, hu₀⟩
        have hsub : reducedExponents q 0 ⊆ S := by
          intro u _
          have heq : u = u₀ := funext fun i ↦ i.elim0
          rwa [heq]
        have heq_univ : S = reducedExponents q 0 := Finset.Subset.antisymm hS.subset hsub
        subst heq_univ
        have hcard : #(reducedExponents q 0) = 1 := by simp [card_reducedExponents]
        have hrad : radixDownset q 0 1 = reducedExponents q 0 := by
          ext u
          simp only [mem_radixDownset_iff, and_iff_left_iff_imp]
          intro _
          have hu0 : u = fun _ ↦ 0 := funext fun i ↦ i.elim0
          rw [hu0, radixVal_zero]
          exact Nat.zero_lt_one
        rw [hcard, hrad]
  | m + 1, S, hS, W => by
      classical
      by_cases hq2 : q < 2
      · have hpow_le : q ^ (m + 1) ≤ 1 := by
          rcases Nat.eq_zero_or_pos q with rfl | hq_pos
          · simp
          · have hq1 : q = 1 := by omega
            subst hq1
            simp
        have hcard_le : #S ≤ 1 := by
          calc
            #S ≤ #(reducedExponents q (m + 1)) := Finset.card_le_card hS.subset
            _ = q ^ (m + 1) := card_reducedExponents q (m + 1)
            _ ≤ 1 := hpow_le
        by_cases h0 : #S = 0
        · have hemp : S = ∅ := Finset.card_eq_zero.mp h0
          subst hemp; simp
        · have h1 : #S = 1 := by omega
          rcases Finset.card_eq_one.mp h1 with ⟨u₀, rfl⟩
          have hu₀_red : u₀ ∈ reducedExponents q (m + 1) :=
            hS.subset (Finset.mem_singleton_self u₀)
          have hu₀_zero : u₀ = fun _ ↦ 0 := by
            ext i
            have hi := (mem_reducedExponents_iff.mp hu₀_red) i
            omega
          subst hu₀_zero
          have hrad : radixDownset q (m + 1) 1 = {fun _ ↦ 0} := by
            ext u
            simp only [mem_radixDownset_iff, Finset.mem_singleton]
            constructor
            · rintro ⟨hu_red, hlt⟩
              have h0 : radixVal q (m + 1) u = radixVal q (m + 1) (fun _ ↦ 0) := by
                rw [radixVal_zero]; omega
              exact radixVal_injective (m + 1) (mem_reducedExponents_iff.mp hu_red)
                (fun i ↦ (mem_reducedExponents_iff.mp hu₀_red) i) h0
            · rintro rfl
              refine ⟨hu₀_red, ?_⟩
              rw [radixVal_zero]
              exact Nat.zero_lt_one
          rw [h1, hrad]
      · have hq : 2 ≤ q := by omega
        let N := #S
        suffices hwf : ∀ (φ : ℕ) (T : Finset (Fin (m + 1) → ℕ)),
            IsDownset q (m + 1) T → #T = N →
            (∑ u ∈ T, radixVal q (m + 1) u) = φ →
            #(T.filter fun u ↦ W ≤ expWeight (m + 1) u) ≤
              #((radixDownset q (m + 1) N).filter fun u ↦ W ≤ expWeight (m + 1) u) from
          hwf _ S hS rfl rfl
        intro φ
        induction φ using Nat.strong_induction_on with
        | ind φ ih_phi =>
          intro T hT hTN hTphi
          by_cases hT_eq : T = radixDownset q (m + 1) N
          · rw [hT_eq]
          · by_cases hcomp : ∃ i : Fin (m + 1), compressCoord q m i T ≠ T
            · rcases hcomp with ⟨i, hi_ne⟩
              have hprops := compressCoord_props q (by omega) m
                (radixDownset_weight_count_ge q m) T hT W i
              rw [hTN, hTphi] at hprops
              exact le_trans hprops.2.2.1
                (ih_phi _ (hprops.2.2.2 hi_ne) _ hprops.1 hprops.2.1 rfl)
            · push Not at hcomp
              by_cases hcomp2 : ∃ (m₀ : ℕ) (hm₀ : m = m₀ + 1) (j : Fin (m₀ + 1)),
                  compress2D q m₀ j (by simpa [hm₀] using T) ≠ by simpa [hm₀] using T
              · rcases hcomp2 with ⟨m₀, rfl, j, hj_ne⟩
                have hprops := compress2D_props q (by omega) m₀ j T hT W
                rw [hTN, hTphi] at hprops
                exact le_trans hprops.2.2.1
                  (ih_phi _ (hprops.2.2.2 hj_ne) _ hprops.1 hprops.2.1 rfl)
              · push Not at hcomp2
                have hT_nonempty : T.Nonempty := by
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty] at hemp
                  have hN0 : N = 0 := by rw [← hTN, hemp, Finset.card_empty]
                  apply hT_eq
                  rw [hemp, hN0, radixDownset_zero]
                let Outside := reducedExponents q (m + 1) \ T
                have hOut_nonempty : Outside.Nonempty := by
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
                  have heq_univ : T = reducedExponents q (m + 1) :=
                    Finset.Subset.antisymm hT.subset hemp
                  have hN_pow : N = q ^ (m + 1) := by
                    rw [← hTN, heq_univ, card_reducedExponents]
                  apply hT_eq
                  rw [heq_univ, hN_pow, radixDownset_pow]
                obtain ⟨u, huT, hu_max⟩ :=
                  Finset.exists_max_image T (radixVal q (m + 1)) hT_nonempty
                obtain ⟨v, hvOut, hv_min⟩ :=
                  Finset.exists_min_image Outside (radixVal q (m + 1)) hOut_nonempty
                have hv_red : v ∈ reducedExponents q (m + 1) := (Finset.mem_sdiff.mp hvOut).1
                have hv_notT : v ∉ T := (Finset.mem_sdiff.mp hvOut).2
                have hvu_lt : radixVal q (m + 1) v < radixVal q (m + 1) u := by
                  by_contra hge
                  push Not at hge
                  rcases lt_or_eq_of_le hge with hlt | heq
                  · apply hT_eq
                    rw [← hTN]
                    exact radixDownset_eq_of_card hT.subset fun w hw z hz ↦
                      lt_of_le_of_lt (hu_max w hw) (lt_of_lt_of_le hlt (hv_min z hz))
                  · have huv : u = v := radixVal_injective (m + 1)
                      (mem_reducedExponents_iff.mp (hT.subset huT))
                      (mem_reducedExponents_iff.mp hv_red) heq
                    exact hv_notT (huv ▸ huT)
                let c := v (Fin.last m)
                let v' : Fin m → ℕ := fun j ↦ v j.castSucc
                have hv_eq : v = Fin.snoc v' c := by
                  ext k; refine Fin.lastCases (by simp [c]) (fun j ↦ by simp [v']) k
                have hc_lt : c < q := (mem_reducedExponents_iff.mp hv_red) (Fin.last m)
                let d := u (Fin.last m)
                let u' : Fin m → ℕ := fun j ↦ u j.castSucc
                have hu_eq : u = Fin.snoc u' d := by
                  ext k; refine Fin.lastCases (by simp [d]) (fun j ↦ by simp [u']) k
                have hd_lt : d < q := (mem_reducedExponents_iff.mp (hT.subset huT)) (Fin.last m)
                have hv'_red : v' ∈ reducedExponents q m :=
                  mem_reducedExponents_iff.mpr fun j ↦ (mem_reducedExponents_iff.mp hv_red) _
                have hc_lt_d : c < d := by
                  by_contra hge_cd
                  have hv_val : radixVal q (m + 1) v = c * q ^ m + radixVal q m v' := by
                    conv_lhs => rw [hv_eq]; exact radixVal_snoc q m v' c
                  have hu_val : radixVal q (m + 1) u = d * q ^ m + radixVal q m u' := by
                    conv_lhs => rw [hu_eq]; exact radixVal_snoc q m u' d
                  have hu'_lt : radixVal q m u' < q ^ m :=
                    radixVal_lt_pow m fun j ↦
                      (mem_reducedExponents_iff.mp (hT.subset huT)) j.castSucc
                  rcases lt_or_eq_of_le (Nat.not_lt.mp hge_cd) with hdc | hde
                  · have hlt_cd : (d + 1) * q ^ m ≤ c * q ^ m := Nat.mul_le_mul_right _ hdc
                    have hdist : (d + 1) * q ^ m = d * q ^ m + q ^ m := by ring
                    rw [hv_val, hu_val] at hvu_lt
                    omega
                  · have hde' : d = c := hde
                    have hv'_lt_u' : radixVal q m v' ≤ radixVal q m u' := by
                      rw [hv_val, hu_val, hde'] at hvu_lt
                      omega
                    have hins_u : (Fin.last m).insertNth
                        (α := fun _ : Fin (m + 1) ↦ ℕ) c u' ∈ T := by
                      have heq_u : (Fin.last m).insertNth
                          (α := fun _ : Fin (m + 1) ↦ ℕ) c u' = u := by
                        rw [hu_eq, hde']
                        ext k; refine Fin.lastCases (by simp) (fun j ↦ by simp) k
                      rwa [heq_u]
                    have hins_v := compressCoord_swap_mem (Fin.last m) (hcomp (Fin.last m)) hc_lt
                      hins_u hv'_red hv'_lt_u'
                    have heq_v : (Fin.last m).insertNth
                        (α := fun _ : Fin (m + 1) ↦ ℕ) c v' = v := by
                      rw [hv_eq]
                      ext k; refine Fin.lastCases (by simp) (fun j ↦ by simp) k
                    exact hv_notT (heq_v ▸ hins_v)
                have hm_pos : 0 < m := by
                  by_contra hm0
                  have hm_eq : m = 0 := by omega
                  subst hm_eq
                  apply hv_notT
                  refine hT.down huT fun k ↦ ?_
                  refine Fin.lastCases ?_ (fun j ↦ j.elim0) k
                  change c ≤ d
                  omega
                have hd_eq_c1 : d = c + 1 := by
                  by_contra hne_d
                  have hcd2 : c + 2 ≤ d := by omega
                  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
                  let j_last : Fin (m₀ + 1) := Fin.last m₀
                  have hcomp_2 : compress2D q m₀ j_last T = T := by
                    simpa using hcomp2 m₀ rfl j_last
                  have h0_memT :
                      Fin.snoc (α := fun _ : Fin (m₀ + 2) ↦ ℕ) (fun _ : Fin (m₀ + 1) ↦ 0) d ∈
                        T :=
                    hT.down huT fun k ↦
                      Fin.lastCases (by simp [d]) (fun _ ↦ by simp) k
                  have h0_ins : j_last.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) 0
                      (Fin.snoc (fun _ : Fin m₀ ↦ 0) d) ∈ T := by
                    have heq : j_last.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) 0
                        (Fin.snoc (fun _ : Fin m₀ ↦ 0) d) =
                        Fin.snoc (α := fun _ : Fin (m₀ + 2) ↦ ℕ) (fun _ : Fin (m₀ + 1) ↦ 0) d := by
                      dsimp only [j_last]
                      rw [insertNth_lastCastSucc_snoc]
                      congr 1
                      ext r
                      refine Fin.lastCases (by simp) (fun _ ↦ by simp) r
                    rwa [heq]
                  have hp1_red : ![q - 1, c + 1] ∈ reducedExponents q 2 := by
                    rw [mem_reducedExponents_iff]
                    intro i; fin_cases i
                    · simp; omega
                    · simp; omega
                  have h1_ins := compress2D_swap_mem (p₁ := ![0, d]) (p₂ := ![q - 1, c + 1])
                    j_last hcomp_2 (mem_reducedExponents_iff.mpr fun _ ↦ by omega)
                    h0_ins hp1_red
                    (by
                      have hrad1 : radixVal q 2 ![q - 1, c + 1] = (c + 1) * q + (q - 1) := by
                        rw [radixVal_pair]
                        simp
                      have hrad2 : radixVal q 2 ![0, d] = d * q := by
                        rw [radixVal_pair]
                        simp
                      have hmul : (c + 2) * q ≤ d * q := Nat.mul_le_mul_right q hcd2
                      have hdist : (c + 2) * q = (c + 1) * q + q := by ring
                      omega)
                  have h1_last : (Fin.last (m₀ + 1)).insertNth
                      (α := fun _ : Fin (m₀ + 2) ↦ ℕ) (c + 1)
                      (Fin.snoc (fun _ : Fin m₀ ↦ 0) (q - 1)) ∈ T := by
                    have heq : (Fin.last (m₀ + 1)).insertNth
                        (α := fun _ : Fin (m₀ + 2) ↦ ℕ) (c + 1)
                        (Fin.snoc (fun _ : Fin m₀ ↦ 0) (q - 1)) =
                        j_last.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ)
                          (![q - 1, c + 1] 0)
                          (Fin.snoc (fun _ : Fin m₀ ↦ 0) (![q - 1, c + 1] 1)) := by
                      dsimp only [j_last]
                      rw [insertNth_last_eq_snoc, insertNth_lastCastSucc_snoc]
                      simp
                    rwa [heq]
                  let y_max : Fin (m₀ + 1) → ℕ := Fin.snoc (fun _ : Fin m₀ ↦ q - 1) 0
                  have h2_last := compressCoord_swap_mem
                    (w₁ := Fin.snoc (fun _ : Fin m₀ ↦ 0) (q - 1)) (w₂ := y_max)
                    (Fin.last (m₀ + 1)) (hcomp (Fin.last (m₀ + 1))) (by omega) h1_last
                    (mem_reducedExponents_iff.mpr fun r ↦
                      Fin.lastCases (by simp [y_max]; omega) (fun r₀ ↦ by simp [y_max]; omega) r)
                    (by
                      have hrad_y : radixVal q (m₀ + 1) y_max =
                          radixVal q m₀ (fun _ : Fin m₀ ↦ q - 1) := by
                        dsimp [y_max]; rw [radixVal_snoc]; ring
                      have hrad_s :
                          radixVal q (m₀ + 1) (Fin.snoc (fun _ : Fin m₀ ↦ 0) (q - 1)) =
                            (q - 1) * q ^ m₀ := by
                        rw [radixVal_snoc, radixVal_zero, add_zero]
                      have hy_lt : radixVal q m₀ (fun _ : Fin m₀ ↦ q - 1) < q ^ m₀ :=
                        radixVal_lt_pow m₀ fun _ ↦ by omega
                      have hpow_le : q ^ m₀ ≤ (q - 1) * q ^ m₀ :=
                        Nat.le_mul_of_pos_left _ (by omega)
                      omega)
                  have h2_ins : j_last.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) 0
                      (Fin.snoc (fun _ : Fin m₀ ↦ q - 1) (c + 1)) ∈ T := by
                    have heq : j_last.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) 0
                        (Fin.snoc (fun _ : Fin m₀ ↦ q - 1) (c + 1)) =
                        (Fin.last (m₀ + 1)).insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ)
                          (c + 1) y_max := by
                      dsimp only [j_last, y_max]
                      rw [insertNth_lastCastSucc_snoc, insertNth_last_eq_snoc]
                    rwa [heq]
                  have hp2_red : ![q - 1, c] ∈ reducedExponents q 2 := by
                    rw [mem_reducedExponents_iff]
                    intro i; fin_cases i
                    · simp; omega
                    · simp; omega
                  have h3_ins := compress2D_swap_mem (p₁ := ![0, c + 1]) (p₂ := ![q - 1, c])
                    j_last hcomp_2 (mem_reducedExponents_iff.mpr fun _ ↦ by omega)
                    h2_ins hp2_red
                    (by
                      have hrad1 : radixVal q 2 ![q - 1, c] = c * q + (q - 1) := by
                        rw [radixVal_pair]
                        simp
                      have hrad2 : radixVal q 2 ![0, c + 1] = (c + 1) * q := by
                        rw [radixVal_pair]
                        simp
                      have hdist : (c + 1) * q = c * q + q := by ring
                      omega)
                  have h3_memT : Fin.snoc (α := fun _ : Fin (m₀ + 2) ↦ ℕ)
                      (fun _ : Fin (m₀ + 1) ↦ q - 1) c ∈ T := by
                    have heq : Fin.snoc (α := fun _ : Fin (m₀ + 2) ↦ ℕ)
                        (fun _ : Fin (m₀ + 1) ↦ q - 1) c =
                        j_last.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) (![q - 1, c] 0)
                          (Fin.snoc (fun _ : Fin m₀ ↦ q - 1) (![q - 1, c] 1)) := by
                      dsimp only [j_last]
                      rw [insertNth_lastCastSucc_snoc]
                      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
                      congr 1
                      ext r
                      refine Fin.lastCases (by simp) (fun _ ↦ by simp) r
                    rwa [heq]
                  apply hv_notT
                  refine hT.down h3_memT fun k ↦ ?_
                  refine Fin.lastCases (by simp [c]) (fun r ↦ ?_) k
                  have hr := (mem_reducedExponents_iff.mp hv_red) r.castSucc
                  rw [Fin.snoc_castSucc]
                  omega
                have hu'_lt_v' : ∀ j : Fin m, u' j < v' j := by
                  intro j
                  by_contra hge_j
                  push Not at hge_j
                  let i : Fin (m + 1) := j.castSucc
                  let w : Fin (m + 1) → ℕ :=
                    i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) (u' j)
                      (fun k ↦ v (i.succAbove k))
                  have hvw : ∀ k : Fin (m + 1), v k ≤ w k := fun k ↦ by
                    refine Fin.succAboveCases i ?_ (fun r ↦ by simp [w]) k
                    simp only [w, Fin.insertNth_apply_same, i]
                    exact hge_j
                  have hw_notT : w ∉ T := fun hwT ↦ hv_notT (hT.down hwT hvw)
                  have hu_eq_ins : i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) (u' j)
                      (fun k ↦ u (i.succAbove k)) ∈ T := by
                    have hui : u i = u' j := by simp [i, u']
                    rw [← hui, eq_insertNth i u]
                    exact huT
                  obtain ⟨m₀, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
                  have hw_proj_red : (fun k ↦ v (i.succAbove k)) ∈ reducedExponents q m :=
                    mem_reducedExponents_iff.mpr fun k ↦
                      (mem_reducedExponents_iff.mp hv_red) (i.succAbove k)
                  have hw_proj_lt_u :
                      radixVal q m (fun k ↦ v (i.succAbove k)) ≤
                        radixVal q m (fun k ↦ u (i.succAbove k)) := by
                    subst hm_eq
                    have hlast_sa : i.succAbove (Fin.last m₀) = Fin.last (m₀ + 1) := by
                      have hle_cs : i ≤ (Fin.last m₀).castSucc := by
                        dsimp [i]
                        exact Fin.castSucc_le_castSucc_iff.mpr (Fin.is_le j)
                      rw [Fin.succAbove_of_le_castSucc i (Fin.last m₀) hle_cs]
                      rfl
                    have hw_split :
                        radixVal q (m₀ + 1) (fun k ↦ v (i.succAbove k)) =
                          c * q ^ m₀ +
                            radixVal q m₀ (fun r : Fin m₀ ↦ v (i.succAbove r.castSucc)) := by
                      have heq_snoc : (fun k : Fin (m₀ + 1) ↦ v (i.succAbove k)) =
                          Fin.snoc (fun r : Fin m₀ ↦ v (i.succAbove r.castSucc)) c := by
                        ext k
                        refine Fin.lastCases ?_ (fun r ↦ by simp) k
                        simp [hlast_sa, c]
                      conv_lhs => rw [heq_snoc]
                      exact radixVal_snoc q m₀ _ c
                    have hu_split :
                        radixVal q (m₀ + 1) (fun k ↦ u (i.succAbove k)) =
                          d * q ^ m₀ +
                            radixVal q m₀ (fun r : Fin m₀ ↦ u (i.succAbove r.castSucc)) := by
                      have heq_snoc : (fun k : Fin (m₀ + 1) ↦ u (i.succAbove k)) =
                          Fin.snoc (fun r : Fin m₀ ↦ u (i.succAbove r.castSucc)) d := by
                        ext k
                        refine Fin.lastCases ?_ (fun r ↦ by simp) k
                        simp [hlast_sa, d]
                      conv_lhs => rw [heq_snoc]
                      exact radixVal_snoc q m₀ _ d
                    have hw_pref_lt :
                        radixVal q m₀ (fun r : Fin m₀ ↦ v (i.succAbove r.castSucc)) < q ^ m₀ :=
                      radixVal_lt_pow m₀ fun r ↦
                        (mem_reducedExponents_iff.mp hv_red) (i.succAbove r.castSucc)
                    have hmul : (c + 1) * q ^ m₀ = c * q ^ m₀ + q ^ m₀ := by ring
                    have hcd_le : c + 1 ≤ d := hc_lt_d
                    have hpow_cd : (c + 1) * q ^ m₀ ≤ d * q ^ m₀ :=
                      Nat.mul_le_mul_right _ hcd_le
                    rw [hw_split, hu_split]
                    omega
                  exact hw_notT (compressCoord_swap_mem i (hcomp i)
                    ((mem_reducedExponents_iff.mp (hT.subset huT)) j.castSucc)
                    hu_eq_ins hw_proj_red hw_proj_lt_u)
                have hwt_uv : expWeight (m + 1) u ≤ expWeight (m + 1) v := by
                  have hsum_lt : expWeight m u' + m ≤ expWeight m v' := by
                    rw [expWeight_eq_sum, expWeight_eq_sum]
                    calc
                      (∑ j : Fin m, u' j) + m = ∑ j : Fin m, (u' j + 1) := by
                          simp [Finset.sum_add_distrib]
                      _ ≤ ∑ j : Fin m, v' j := Finset.sum_le_sum fun j _ ↦ hu'_lt_v' j
                  rw [hu_eq, hv_eq, expWeight_snoc, expWeight_snoc]
                  omega
                let T' := insert v (T.erase u)
                have hT'_down : IsDownset q (m + 1) T' := by
                  refine isDownset_mk ?_ fun w hw z hle ↦ ?_
                  · intro w hw
                    rcases Finset.mem_insert.mp hw with rfl | hw_er
                    · exact hv_red
                    · exact hT.subset (Finset.mem_of_mem_erase hw_er)
                  · rcases eq_or_ne v z with rfl | hzv
                    · exact Finset.mem_insert_self v _
                    · have hz_red : z ∈ reducedExponents q (m + 1) := by
                        rw [mem_reducedExponents_iff] at hv_red ⊢
                        rcases Finset.mem_insert.mp hw with h_wv | hw_er
                        · rw [h_wv] at hle
                          intro k; exact lt_of_le_of_lt (hle k) (hv_red k)
                        · intro k
                          exact lt_of_le_of_lt (hle k)
                            ((mem_reducedExponents_iff.mp
                              (hT.subset (Finset.mem_of_mem_erase hw_er))) k)
                      have hz_val_lt : radixVal q (m + 1) z < radixVal q (m + 1) u := by
                        rcases Finset.mem_insert.mp hw with h_wv | hw_er
                        · rw [h_wv] at hle
                          have hle_v := radixVal_le_of_forall_le (q := q) (m + 1) hle
                          exact lt_of_le_of_lt hle_v hvu_lt
                        · have hle_w := radixVal_le_of_forall_le (q := q) (m + 1) hle
                          have hw_u := hu_max w (Finset.mem_of_mem_erase hw_er)
                          have hzu : z ≠ u := fun hzu ↦ by
                            have heq_zu : z = u := hzu
                            subst heq_zu
                            have hne := (Finset.mem_erase.mp hw_er).1
                            have hle_wu : radixVal q (m + 1) w ≤ radixVal q (m + 1) z := by omega
                            have heq_wu := radixVal_injective (m + 1)
                              (mem_reducedExponents_iff.mp
                                (hT.subset (Finset.mem_of_mem_erase hw_er)))
                              (mem_reducedExponents_iff.mp hz_red) (le_antisymm hle_wu hle_w)
                            exact hne heq_wu
                          have hne_val : radixVal q (m + 1) z ≠ radixVal q (m + 1) u := fun heq ↦
                            hzu (radixVal_injective (m + 1) (mem_reducedExponents_iff.mp hz_red)
                              (mem_reducedExponents_iff.mp (hT.subset huT)) heq)
                          omega
                      have hz_memT : z ∈ T := by
                        rcases Finset.mem_insert.mp hw with h_wv | hw_er
                        · rw [h_wv] at hle
                          by_contra hz_notT
                          have hmin := hv_min z (Finset.mem_sdiff.mpr ⟨hz_red, hz_notT⟩)
                          have hle_v := radixVal_le_of_forall_le (q := q) (m + 1) hle
                          have heq_v : z = v := radixVal_injective (m + 1)
                            (mem_reducedExponents_iff.mp hz_red)
                            (mem_reducedExponents_iff.mp hv_red) (le_antisymm hle_v hmin)
                          exact hzv heq_v.symm
                        · exact hT.down (Finset.mem_of_mem_erase hw_er) hle
                      exact Finset.mem_insert_of_mem
                        (Finset.mem_erase.mpr ⟨fun hzu ↦ by subst hzu; omega, hz_memT⟩)
                have hT'_card : #T' = N := by
                  have hv_not_er : v ∉ T.erase u := fun h ↦ hv_notT (Finset.mem_of_mem_erase h)
                  rw [Finset.card_insert_of_notMem hv_not_er, Finset.card_erase_of_mem huT, hTN]
                  have hpos : 0 < #T := Finset.card_pos.mpr hT_nonempty
                  omega
                have hT'_phi : (∑ w ∈ T', radixVal q (m + 1) w) < φ := by
                  have hv_not_er : v ∉ T.erase u := fun h ↦ hv_notT (Finset.mem_of_mem_erase h)
                  have hsum_er := Finset.add_sum_erase T (radixVal q (m + 1)) huT
                  calc
                    ∑ w ∈ T', radixVal q (m + 1) w =
                        radixVal q (m + 1) v + ∑ w ∈ T.erase u, radixVal q (m + 1) w :=
                      Finset.sum_insert hv_not_er
                    _ < radixVal q (m + 1) u + ∑ w ∈ T.erase u, radixVal q (m + 1) w :=
                      Nat.add_lt_add_right hvu_lt _
                    _ = φ := hsum_er.trans hTphi
                have hT'_wt : #(T.filter fun w ↦ W ≤ expWeight (m + 1) w) ≤
                    #(T'.filter fun w ↦ W ≤ expWeight (m + 1) w) := by
                  have hv_not_er : v ∉ T.erase u := fun h ↦ hv_notT (Finset.mem_of_mem_erase h)
                  by_cases huW : W ≤ expWeight (m + 1) u
                  · have hvW : W ≤ expWeight (m + 1) v := le_trans huW hwt_uv
                    have h1 : T.filter (fun w ↦ W ≤ expWeight (m + 1) w) =
                        insert u ((T.erase u).filter fun w ↦ W ≤ expWeight (m + 1) w) := by
                      ext w
                      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                      constructor
                      · rintro ⟨hwT, hwW⟩
                        by_cases hwu : w = u
                        · exact Or.inl hwu
                        · exact Or.inr ⟨⟨hwu, hwT⟩, hwW⟩
                      · rintro (rfl | ⟨⟨_, hwT⟩, hwW⟩)
                        · exact ⟨huT, huW⟩
                        · exact ⟨hwT, hwW⟩
                    have h2 : T'.filter (fun w ↦ W ≤ expWeight (m + 1) w) =
                        insert v ((T.erase u).filter fun w ↦ W ≤ expWeight (m + 1) w) := by
                      ext w
                      simp only [T', Finset.mem_filter, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hw_er, hwW⟩
                        · exact Or.inl rfl
                        · exact Or.inr ⟨hw_er, hwW⟩
                      · rintro (rfl | ⟨hw_er, hwW⟩)
                        · exact ⟨Or.inl rfl, hvW⟩
                        · exact ⟨Or.inr hw_er, hwW⟩
                    rw [h1, h2,
                      Finset.card_insert_of_notMem (fun h ↦ by simp at h),
                      Finset.card_insert_of_notMem
                        (fun h ↦ hv_not_er (Finset.mem_of_mem_filter _ h))]
                  · have hsub : T.filter (fun w ↦ W ≤ expWeight (m + 1) w) ⊆
                        T'.filter (fun w ↦ W ≤ expWeight (m + 1) w) := by
                      intro w hw
                      simp only [T', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hw ⊢
                      refine ⟨Or.inr ⟨?_, hw.1⟩, hw.2⟩
                      intro hwu; subst hwu; exact huW hw.2
                    exact Finset.card_le_card hsub
                exact le_trans hT'_wt (ih_phi _ hT'_phi T' hT'_down hT'_card rfl)

private lemma pairwise_radixVal_gt_rmExponentsList (q : ℕ) :
    ∀ (r m : ℕ), (rmExponentsList q r m).Pairwise fun a b ↦ radixVal q m b < radixVal q m a
  | r, 0 => by
      rw [rmExponentsList_zero_vars]
      exact List.pairwise_singleton _ _
  | r, m + 1 => by
      rw [rmExponentsList_succ_vars, List.pairwise_flatten]
      refine ⟨?_, ?_⟩
      · intro l hl
        rcases List.mem_map.mp hl with ⟨idx, _, rfl⟩
        rw [List.pairwise_map]
        refine (pairwise_radixVal_gt_rmExponentsList q _ m).imp fun {a b} hlt ↦ ?_
        simp only [radixVal_snoc]
        omega
      · rw [List.pairwise_map]
        have hrange : (List.range (min r (q - 1) + 1)).Pairwise
            fun idx₁ idx₂ ↦ idx₁ < idx₂ ∧ idx₂ < min r (q - 1) + 1 := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [List.getElem_range, List.length_range] at hi hj ⊢
          omega
        refine hrange.imp fun {idx₁ idx₂} hlt l₁ hl₁ l₂ hl₂ ↦ ?_
        rcases List.mem_map.mp hl₁ with ⟨a', _, rfl⟩
        rcases List.mem_map.mp hl₂ with ⟨b', hb', rfl⟩
        simp only [radixVal_snoc]
        by_cases hq0 : q = 0
        · subst hq0
          omega
        · have hb'_lt : radixVal q m b' < q ^ m :=
            radixVal_lt_pow m
              (mem_reducedExponentsLE_iff.mp
                (mem_reducedExponentsLE_of_mem_rmExponentsList (by omega) hb')).1
          have hd_lt : min r (q - 1) - idx₂ < min r (q - 1) - idx₁ := by
            rcases hlt with ⟨h12, h2⟩
            omega
          have hmul : (min r (q - 1) - idx₂ + 1) * q ^ m ≤ (min r (q - 1) - idx₁) * q ^ m :=
            Nat.mul_le_mul_right _ hd_lt
          have hdist : (min r (q - 1) - idx₂ + 1) * q ^ m =
              (min r (q - 1) - idx₂) * q ^ m + q ^ m := by ring
          omega

/-- Strict monotonicity of `radixVal q m (complExp q m (rmExponentsList q r m)[s])` in `s`. -/
theorem radixVal_complExp_strictMono_rmExponentsList {q : ℕ} (hq : 1 ≤ q) (r m : ℕ)
    {s₁ s₂ : Fin (rmExponentsList q r m).length} (hs : s₁ < s₂) :
    radixVal q m (complExp q m (rmExponentsList q r m)[s₁]) <
      radixVal q m (complExp q m (rmExponentsList q r m)[s₂]) := by
  have hp := List.pairwise_iff_getElem.mp (pairwise_radixVal_gt_rmExponentsList q r m)
    s₁.1 s₂.1 s₁.2 s₂.2 hs
  have he₁ := (mem_reducedExponentsLE_iff.mp
    (mem_reducedExponentsLE_of_mem_rmExponentsList hq (List.getElem_mem s₁.2))).1
  have he₂ := (mem_reducedExponentsLE_iff.mp
    (mem_reducedExponentsLE_of_mem_rmExponentsList hq (List.getElem_mem s₂.2))).1
  have hadd₁ := radixVal_complExp_add hq m he₁
  have hadd₂ := radixVal_complExp_add hq m he₂
  change radixVal q m (complExp q m (rmExponentsList q r m)[s₁.1]) <
    radixVal q m (complExp q m (rmExponentsList q r m)[s₂.1])
  omega

/-- **Clements–Lindström up-shadow lower bound**: if
$A \subseteq \mathrm{reducedExponentsLE}\, q\, r\, m$ has cardinality $s + 1$, then
$1 + \mathrm{radix}_q(q - 1 - e^{(s)}) \le |\mathrm{UpShadow}(A)|$. -/
theorem exists_compl_radixVal_le_of_upShadow {q : ℕ} (hq : 1 ≤ q) (r m : ℕ)
    {A : Finset (Fin m → ℕ)} (hA : A ⊆ reducedExponentsLE q (r : ℤ) m)
    (s : Fin (rmExponentsList q r m).length) (hA_card : #A = s.1 + 1) :
    1 + radixVal q m (complExp q m (rmExponentsList q r m)[s]) ≤ #(upShadow q m A) := by
  classical
  let U := upShadow q m A
  let Uc := U.image (complExp q m)
  let Ac := A.image (complExp q m)
  have hinj_red : Set.InjOn (complExp q m) ↑(reducedExponents q m) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [← complExp_involutive hu₁, ← complExp_involutive hu₂, heq]
  have hU_sub : U ⊆ reducedExponents q m := fun u hu ↦ (mem_upShadow_iff.mp hu).1
  have hA_red : A ⊆ reducedExponents q m := fun a ha ↦
    mem_reducedExponents_iff.mpr (mem_reducedExponentsLE_iff.mp (hA ha)).1
  have hUc_card : #Uc = #U := Finset.card_image_of_injOn (hinj_red.mono hU_sub)
  have hAc_card : #Ac = #A := Finset.card_image_of_injOn (hinj_red.mono hA_red)
  have hAU : A ⊆ U := fun a ha ↦
    mem_upShadow_iff.mpr ⟨hA_red ha, a, ha, fun _ ↦ le_rfl⟩
  have hUc_down : IsDownset q m Uc := by
    refine isDownset_mk ?_ fun v hv v' hle ↦ ?_
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      exact complExp_mem_reducedExponents (hU_sub hu)
    · rcases Finset.mem_image.mp hv with ⟨u, huU, rfl⟩
      have hu_red := mem_reducedExponents_iff.mp (hU_sub huU)
      have hv'_red : v' ∈ reducedExponents q m :=
        mem_reducedExponents_iff.mpr fun i ↦ by
          have hi := hu_red i
          have hlei := hle i
          rw [complExp_apply] at hlei
          omega
      let u' := complExp q m v'
      have hu'_red : u' ∈ reducedExponents q m := complExp_mem_reducedExponents hv'_red
      rcases (mem_upShadow_iff.mp huU).2 with ⟨a, ha, hau⟩
      have hau' : ∀ i, a i ≤ u' i := fun i ↦ by
        have hi := hu_red i
        have hlei := hle i
        have haui := hau i
        dsimp only [u']
        rw [complExp_apply] at hlei ⊢
        omega
      have hu'_memU : u' ∈ U := mem_upShadow_iff.mpr ⟨hu'_red, a, ha, hau'⟩
      exact Finset.mem_image.mpr ⟨u', hu'_memU, complExp_involutive hv'_red⟩
  let W := m * (q - 1) - r
  have hAc_sub : Ac ⊆ Uc.filter fun b ↦ W ≤ expWeight m b := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hAU ha), ?_⟩
    have hwt_add := expWeight_complExp (hA_red ha)
    have ha_deg : expWeight m a ≤ r := by
      have hle := (mem_reducedExponentsLE_iff.mp (hA ha)).2
      rw [expWeight_eq_sum]
      exact_mod_cast hle
    dsimp [W]
    omega
  have hcount_ge : s.1 + 1 ≤ #((radixDownset q m (#U)).filter fun b ↦ W ≤ expWeight m b) := by
    calc
      s.1 + 1 = #Ac := by omega
      _ ≤ #(Uc.filter fun b ↦ W ≤ expWeight m b) := Finset.card_le_card hAc_sub
      _ ≤ #((radixDownset q m (#Uc)).filter fun b ↦ W ≤ expWeight m b) :=
          radixDownset_weight_count_ge q m Uc hUc_down W
      _ = #((radixDownset q m (#U)).filter fun b ↦ W ≤ expWeight m b) := by rw [hUc_card]
  let e_s := (rmExponentsList q r m)[s]
  by_contra hlt
  push Not at hlt
  have hlt_len : ∀ i : {x // x ∈ Finset.range s.1}, i.1 < (rmExponentsList q r m).length :=
    fun i ↦ lt_trans (Finset.mem_range.mp i.2) s.2
  have hsub_init : ((radixDownset q m (#U)).filter fun b ↦ W ≤ expWeight m b) ⊆
      (Finset.range s.1).attach.image fun i ↦
        complExp q m ((rmExponentsList q r m)[i.1]'(hlt_len i)) := by
    intro b hb
    simp only [Finset.mem_filter, mem_radixDownset_iff] at hb
    rcases hb with ⟨⟨hb_red, hb_val⟩, hb_wt⟩
    let e := complExp q m b
    have he_red : e ∈ reducedExponents q m := complExp_mem_reducedExponents hb_red
    have he_deg : expWeight m e ≤ r := by
      have hadd := expWeight_complExp hb_red
      change expWeight m e + expWeight m b = m * (q - 1) at hadd
      have hmul_le : expWeight m e ≤ m * (q - 1) := by
        rw [expWeight_eq_sum]
        have hsum := Finset.sum_le_sum (s := Finset.univ)
          (f := fun i : Fin m ↦ e i) (g := fun _ : Fin m ↦ q - 1)
          fun _ _ ↦ by dsimp only [e]; rw [complExp_apply]; exact Nat.sub_le _ _
        simpa using hsum
      change m * (q - 1) - r ≤ expWeight m b at hb_wt
      omega
    have he_memLE : e ∈ reducedExponentsLE q (r : ℤ) m :=
      mem_reducedExponentsLE_iff.mpr ⟨mem_reducedExponents_iff.mp he_red, by
        rw [expWeight_eq_sum] at he_deg; exact_mod_cast he_deg⟩
    have he_list : e ∈ rmExponentsList q r m :=
      mem_rmExponentsList_of_mem_reducedExponentsLE he_memLE
    let idx := (rmExponentsList q r m).idxOf e
    have hidx_lt : idx < (rmExponentsList q r m).length := List.idxOf_lt_length_iff.mpr he_list
    have hidx_eq : (rmExponentsList q r m)[idx] = e := List.getElem_idxOf hidx_lt
    have hb_eq : b = complExp q m (rmExponentsList q r m)[idx] := by
      rw [hidx_eq]
      exact (complExp_involutive hb_red).symm
    have hidx_lt_s : idx < s.1 := by
      by_contra hge_s
      push Not at hge_s
      have hle_val : radixVal q m (complExp q m e_s) ≤
          radixVal q m (complExp q m (rmExponentsList q r m)[idx]) := by
        rcases eq_or_lt_of_le hge_s with heq | hgt
        · simp [e_s, heq]
        · exact le_of_lt (radixVal_complExp_strictMono_rmExponentsList hq r m
            (s₁ := s) (s₂ := ⟨idx, hidx_lt⟩) hgt)
      rw [← hb_eq] at hle_val
      change #U < 1 + radixVal q m (complExp q m e_s) at hlt
      omega
    exact Finset.mem_image.mpr
      ⟨⟨idx, Finset.mem_range.mpr hidx_lt_s⟩, Finset.mem_attach _ _, hb_eq.symm⟩
  have hcard_le := Finset.card_le_card hsub_init
  have hcard_rhs :
      #((Finset.range s.1).attach.image fun i ↦
        complExp q m ((rmExponentsList q r m)[i.1]'(hlt_len i))) ≤ s.1 := by
    calc
      _ ≤ #(Finset.range s.1).attach := Finset.card_image_le
      _ = s.1 := by rw [Finset.card_attach, Finset.card_range]
  omega

end ClementsLindstrom

end Papers.arxiv_2305_05157
