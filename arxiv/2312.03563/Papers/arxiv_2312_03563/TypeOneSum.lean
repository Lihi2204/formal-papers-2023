module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Aditya Raut, "A note on the
   chromatic number of the square of a sparse random graph", arXiv:2312.03563,
   https://arxiv.org/abs/2312.03563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03563.Defs
public import Papers.arxiv_2312_03563.ExternalNeighbors
public import Papers.arxiv_2312_03563.MaxDegree

/-!
# Type-1 External Common-Neighbor Sum Bound (Lemma 7)

This module completes Lemma 7 of Frieze–Raut (`arXiv:2312.03563`) in Lean with
standard axioms: Lemma 7(b) for small degrees $2 \le k \le k_0$ and the dyadic summation bound
$A_1(S) \le 5 \varepsilon \Delta |S|$ for all vertex subsets $|S| \le s_0$.

## Main declarations

- `holdsWhp_extCommonNbrCount_le_small_k`: Lemma 7(b), showing w.h.p.
  $a_{k, S} \le (10 \max(c, 1))^{\lfloor k_0 \rfloor} |S|$ uniformly over all $|S| \le s_0$ and
  $2 \le k \le k_0$.
- `holdsWhp_typeOneSum_le`: Lemma 7, combining Lemma 7(a) (`ExternalNeighbors`)
  and Lemma 7(b) over dyadic blocks $(\lfloor \varepsilon \Delta \rfloor / 2^i,
  \lfloor \varepsilon \Delta \rfloor / 2^{i - 1}]$ to yield $A_1(S) \le 5 \varepsilon \Delta |S|$
  w.h.p. for all $|S| \le s_0$.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (Lemma 7, lines 595–600) and Section 3.4 (Proof of Lemma 7, part (b) and dyadic
  summation, lines 711–734): `holdsWhp_extCommonNbrCount_le_small_k`, `holdsWhp_typeOneSum_le`.
-/

public section

namespace Papers.arxiv_2312_03563

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Lemma 7(b): Small-Degree External Common Neighbors (`2 ≤ k ≤ k_0`) -/

/-- **Lemma 7(b)**: w.h.p. for all sets $S$ with $|S| \le s_0$ and all $2 \le k \le k_0$,
$a_{k, S} \le (10 \max(c, 1))^{\lfloor k_0 \rfloor} |S|$. -/
theorem holdsWhp_extCommonNbrCount_le_small_k {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      ∀ S : Finset (Fin n), (S.card : ℝ) ≤ sZeroThreshold c n →
        ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ kZeroParam n →
          (extCommonNbrCount G S k : ℝ) ≤
            (10 * max c 1) ^ ⌊kZeroParam n⌋₊ * (S.card : ℝ)) := by
  rw [holdsWhp_iff_tendsto_compl_zero]
  set B_c : ℝ := 10 * max c 1
  let L_n : ℕ → ℝ := fun n ↦ B_c ^ ⌊kZeroParam n⌋₊
  have hB_ge10 : 10 ≤ B_c := by
    dsimp only [B_c]
    linarith [le_max_right c 1]
  have hL_atTop : Tendsto L_n atTop atTop := by
    have hfl : Tendsto (fun n : ℕ ↦ ⌊kZeroParam n⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp tendsto_kZeroParam_atTop
    exact (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < B_c)).comp hfl
  have hk0_div_n : Tendsto (fun n : ℕ ↦ kZeroParam n / (n : ℝ)) atTop (nhds 0) := by
    have h1 : ∀ᶠ n : ℕ in atTop,
        0 ≤ kZeroParam n / (n : ℝ) ∧ kZeroParam n / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_epsParam_pos,
        eventually_log_div_log_log_sq_le_eps_fkLower] with n hn2 heps ⟨hll1, hlll1, _⟩
      set L := Real.log (n : ℝ)
      set ℓ := Real.log L
      set ℓ₃ := Real.log ℓ
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hn2)
      have hk0_le_ell : kZeroParam n ≤ ℓ := by
        rw [kZeroParam_def, epsParam_sq (by rw [thetaParam_def]; positivity), thetaParam_def]
        rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
        calc 2 * ℓ = ℓ * 2 := mul_comm _ _
          _ ≤ ℓ * (4 * ℓ₃) := by gcongr; linarith
      have hell_le_L : ℓ ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
      exact ⟨by rw [kZeroParam_def]; positivity,
        div_le_div_of_nonneg_right (hk0_le_ell.trans hell_le_L) hn_pos.le⟩
    have hln0 := tendsto_log_pow_div_rpow_zero 1 (a := 1) one_pos
    exact squeeze_zero' (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)
      (hln0.congr fun n ↦ by simp)
  have hs₀_rat := tendsto_sZeroThreshold_div_n_zero hc
  have hbound : ∀ᶠ n : ℕ in atTop,
      (sparseGnp c n).real {G : SimpleGraph (Fin n) | ¬ (∀ S : Finset (Fin n),
          (S.card : ℝ) ≤ sZeroThreshold c n →
            ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ kZeroParam n →
              (extCommonNbrCount G S k : ℝ) ≤ L_n n * (S.card : ℝ))} ≤
        (n : ℝ) ^ (-2 : ℝ) := by
    filter_upwards [eventually_sparseProb_coe_eq hc, eventually_ge_atTop (2 : ℕ),
      eventually_epsParam_pos,
      (tendsto_order.mp hs₀_rat).2 (1 / 2 : ℝ) (by norm_num),
      (tendsto_order.mp hk0_div_n).2 (1 / 2 : ℝ) (by norm_num),
      hL_atTop.eventually_ge_atTop (max 5 (2 * Real.exp 1 * Real.exp c)),
      eventually_log_sq_div_n_le_rpow, eventually_half_pow_log_sq_le_rpow] with
      n hp hn2 heps hs₀_half hk0_half hL_big hlog2 hhalf
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_ge5 : 5 ≤ L_n n := (le_max_left _ _).trans hL_big
    have hL_pos : 0 < L_n n := by linarith
    have hL_half : Real.exp 1 * Real.exp c / L_n n ≤ 1 / 2 := by
      rw [div_le_iff₀ hL_pos]
      linarith [(le_max_right (5 : ℝ) _).trans hL_big]
    let badPair : ℕ → ℕ → Set (SimpleGraph (Fin n)) := fun k s ↦
      {G | ∃ S : Finset (Fin n), S.card = s ∧
        ⌊L_n n * (s : ℝ)⌋₊ + 1 ≤
          ((Finset.univ \ S).filter fun v ↦ k ≤ degIn G S v).card}
    have hcov : {G : SimpleGraph (Fin n) | ¬ (∀ S : Finset (Fin n),
          (S.card : ℝ) ≤ sZeroThreshold c n →
            ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ kZeroParam n →
              (extCommonNbrCount G S k : ℝ) ≤ L_n n * (S.card : ℝ))} ⊆
        ⋃ k ∈ Finset.Icc 2 ⌊kZeroParam n⌋₊,
          ⋃ s ∈ Finset.Icc 2 ⌊sZeroThreshold c n⌋₊, badPair k s := by
      intro G hG
      rw [Set.mem_ofPred_eq] at hG
      push Not at hG
      obtain ⟨S, hSc, k, hk2, hk0, hgt⟩ := hG
      have hcard_le : extCommonNbrCount G S k ≤
          ((Finset.univ \ S).filter fun v ↦ k ≤ degIn G S v).card := by
        classical
        rw [extCommonNbrCount_eq_card_filter]
        refine Finset.card_le_card fun v hv ↦ ?_
        obtain ⟨hvS, hvk⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hvS, hvk.ge⟩
      have hs_ge2 : 2 ≤ S.card := by
        by_contra hlt
        have heq0 : extCommonNbrCount G S k = 0 := by
          classical
          rw [extCommonNbrCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _
          have hle := degIn_le_card G S v
          omega
        rw [heq0, Nat.cast_zero] at hgt
        linarith [show (0 : ℝ) ≤ L_n n * (S.card : ℝ) by positivity]
      have ht_le : ⌊L_n n * (S.card : ℝ)⌋₊ + 1 ≤
          ((Finset.univ \ S).filter fun v ↦ k ≤ degIn G S v).card := by
        have hlt_real : L_n n * (S.card : ℝ) <
            (((Finset.univ \ S).filter fun v ↦ k ≤ degIn G S v).card : ℝ) :=
          hgt.trans_le (by exact_mod_cast hcard_le)
        exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hlt_real)
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk2, Nat.le_floor hk0⟩)
        (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hs_ge2, Nat.le_floor hSc⟩) ⟨S, rfl, ht_le⟩)
    have hterm_le : ∀ k ∈ Finset.Icc 2 ⌊kZeroParam n⌋₊,
        ∀ s ∈ Finset.Icc 2 ⌊sZeroThreshold c n⌋₊,
          (sparseGnp c n).real (badPair k s) ≤ (n : ℝ) ^ (-4 : ℝ) := by
      intro k hk s hs_mem
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs_mem).1
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_le_s₀ : (s : ℝ) ≤ sZeroThreshold c n :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hs_mem).2).trans (Nat.floor_le (by
          rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']; positivity))
      have hs_le_n : (s : ℝ) ≤ (n : ℝ) := by
        have := (div_lt_iff₀ hn_pos).mp hs₀_half
        linarith
      set sn : ℝ := (s : ℝ) / (n : ℝ)
      have hsn_pos : 0 < sn := by positivity
      have hsn_le1 : sn ≤ 1 := (div_le_one hn_pos).mpr hs_le_n
      set t : ℕ := ⌊L_n n * (s : ℝ)⌋₊ + 1
      have ht_gt : L_n n * (s : ℝ) < (t : ℝ) := by
        dsimp only [t]; push_cast; exact Nat.lt_floor_add_one _
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hraw := probReal_exists_subset_extCommonNbr_ge_le hc (n := n) (s := s) (k := k)
        (t := t) hp
      set X : ℝ := ((n : ℝ) * Real.exp 1 / (t : ℝ)) *
        ((s : ℝ) * Real.exp 1 * c / ((k : ℝ) * (n : ℝ))) ^ k
      set X₀ : ℝ := (Real.exp 1 * Real.exp c / L_n n) * sn ^ (k - 1)
      have hX_pos : 0 < X := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hX_le_X₀ : X ≤ X₀ := by
        have h1 : (n : ℝ) * Real.exp 1 / (t : ℝ) ≤ (n : ℝ) * Real.exp 1 / (L_n n * (s : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) ht_gt.le
        have hpow_ec : (Real.exp 1 * c / (k : ℝ)) ^ k ≤ Real.exp c :=
          exp_mul_c_div_k_pow_le_exp hc (by omega)
        have hkm1 : (k - 1) + 1 = k := by omega
        have hsn_k : sn ^ k = sn ^ (k - 1) * sn := by
          calc sn ^ k = sn ^ ((k - 1) + 1) := congrArg _ hkm1.symm
            _ = sn ^ (k - 1) * sn := pow_succ _ _
        have heq_in : (s : ℝ) * Real.exp 1 * c / ((k : ℝ) * (n : ℝ)) =
            sn * (Real.exp 1 * c / (k : ℝ)) := by dsimp only [sn]; ring
        calc X ≤ ((n : ℝ) * Real.exp 1 / (L_n n * (s : ℝ))) *
                (sn ^ k * (Real.exp 1 * c / (k : ℝ)) ^ k) := by
              refine mul_le_mul h1 ?_ (by positivity) (by positivity)
              rw [heq_in, mul_pow]
          _ = (Real.exp 1 / L_n n) * (Real.exp 1 * c / (k : ℝ)) ^ k * sn ^ (k - 1) := by
              rw [hsn_k]
              dsimp only [sn]
              field_simp [hn_pos.ne', hs_pos.ne', hL_pos.ne']
          _ ≤ (Real.exp 1 / L_n n) * Real.exp c * sn ^ (k - 1) := by gcongr
          _ = X₀ := by dsimp only [X₀]; ring
      have hX₀_le1 : X₀ ≤ 1 := by
        calc X₀ ≤ (1 / 2 : ℝ) * 1 :=
              mul_le_mul hL_half (pow_le_one₀ hsn_pos.le hsn_le1) (by positivity) (by norm_num)
          _ ≤ 1 := by norm_num
      have hX_le1 : X ≤ 1 := hX_le_X₀.trans hX₀_le1
      have hX_rpow : X ^ t ≤ X₀ ^ (L_n n * (s : ℝ)) := by
        calc X ^ t = X ^ (t : ℝ) := (Real.rpow_natCast X t).symm
          _ ≤ X ^ (L_n n * (s : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge hX_pos hX_le1 ht_gt.le
          _ ≤ X₀ ^ (L_n n * (s : ℝ)) :=
              Real.rpow_le_rpow hX_pos.le hX_le_X₀ (by positivity)
      have hexp_ge4 : (4 : ℝ) ≤ L_n n * ((k : ℝ) - 1) - 1 := by
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        nlinarith
      have hbase_le : ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s * X ^ t ≤
          ((1 / 2 : ℝ) * sn ^ (4 : ℝ)) ^ (s : ℝ) := by
        have hX₀_split :
            ((n : ℝ) * Real.exp 1 / (s : ℝ)) * X₀ ^ (L_n n) =
              (Real.exp 1 * (Real.exp 1 * Real.exp c / L_n n) ^ L_n n) *
                sn ^ (L_n n * ((k : ℝ) - 1) - 1) := by
          have hsn_eq : (n : ℝ) * Real.exp 1 / (s : ℝ) = Real.exp 1 * sn ^ (-1 : ℝ) := by
            dsimp only [sn]
            rw [Real.rpow_neg_one, inv_div]
            ring
          have hpow_sn : (sn ^ (k - 1)) ^ L_n n = sn ^ (L_n n * ((k : ℝ) - 1)) := by
            rw [← Real.rpow_natCast sn (k - 1), ← Real.rpow_mul hsn_pos.le]
            congr 1
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            ring
          rw [hsn_eq]
          dsimp only [X₀]
          rw [Real.mul_rpow (by positivity) (by positivity), hpow_sn]
          calc (Real.exp 1 * sn ^ (-1 : ℝ)) *
                ((Real.exp 1 * Real.exp c / L_n n) ^ L_n n * sn ^ (L_n n * ((k : ℝ) - 1)))
              = (Real.exp 1 * (Real.exp 1 * Real.exp c / L_n n) ^ L_n n) *
                  (sn ^ (L_n n * ((k : ℝ) - 1)) * sn ^ (-1 : ℝ)) := by ring
            _ = (Real.exp 1 * (Real.exp 1 * Real.exp c / L_n n) ^ L_n n) *
                  sn ^ (L_n n * ((k : ℝ) - 1) - 1) := by
                rw [← Real.rpow_add hsn_pos, ← sub_eq_add_neg]
        have hcoeff : Real.exp 1 * (Real.exp 1 * Real.exp c / L_n n) ^ L_n n ≤ 1 / 2 := by
          have hpow : (Real.exp 1 * Real.exp c / L_n n) ^ L_n n ≤ (1 / 2 : ℝ) ^ (5 : ℝ) := by
            calc (Real.exp 1 * Real.exp c / L_n n) ^ L_n n
                ≤ (1 / 2 : ℝ) ^ L_n n :=
                  Real.rpow_le_rpow (by positivity) hL_half hL_pos.le
              _ ≤ (1 / 2 : ℝ) ^ (5 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hL_ge5
          calc Real.exp 1 * (Real.exp 1 * Real.exp c / L_n n) ^ L_n n
              ≤ 4 * (1 / 2 : ℝ) ^ (5 : ℝ) := by gcongr; exact exp_one_le_four
            _ ≤ 1 / 2 := by norm_num
        have hsn_bound : sn ^ (L_n n * ((k : ℝ) - 1) - 1) ≤ sn ^ (4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hsn_pos hsn_le1 hexp_ge4
        calc ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s * X ^ t
            ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ (s : ℝ) * X₀ ^ (L_n n * (s : ℝ)) := by
              rw [Real.rpow_natCast]
              exact mul_le_mul_of_nonneg_left hX_rpow (by positivity)
          _ = (((n : ℝ) * Real.exp 1 / (s : ℝ)) * X₀ ^ L_n n) ^ (s : ℝ) := by
              rw [Real.rpow_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
          _ = ((Real.exp 1 * (Real.exp 1 * Real.exp c / L_n n) ^ L_n n) *
                sn ^ (L_n n * ((k : ℝ) - 1) - 1)) ^ (s : ℝ) := by rw [hX₀_split]
          _ ≤ ((1 / 2 : ℝ) * sn ^ (4 : ℝ)) ^ (s : ℝ) := by gcongr
      refine (hraw.trans_eq ?_).trans (hbase_le.trans ?_)
      · dsimp only [X]
        rw [mul_assoc, pow_mul, ← mul_pow]
      · by_cases hs_log : (s : ℝ) ≤ (Real.log (n : ℝ)) ^ 2
        · have hsn_log : sn ≤ (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
            calc sn ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by dsimp only [sn]; gcongr
              _ ≤ (n : ℝ) ^ (-((1 : ℝ) / 2)) := hlog2
          have hn12_le1 : (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n))
              (by norm_num)
          have h8 : (8 : ℝ) ≤ 4 * (s : ℝ) := by
            have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
            linarith
          calc ((1 / 2 : ℝ) * sn ^ (4 : ℝ)) ^ (s : ℝ)
              ≤ (1 * sn ^ (4 : ℝ)) ^ (s : ℝ) := by gcongr; norm_num
            _ = sn ^ (4 * (s : ℝ)) := by
                rw [one_mul, ← Real.rpow_mul hsn_pos.le]
            _ ≤ ((n : ℝ) ^ (-((1 : ℝ) / 2))) ^ (4 * (s : ℝ)) :=
                Real.rpow_le_rpow hsn_pos.le hsn_log (by positivity)
            _ ≤ ((n : ℝ) ^ (-((1 : ℝ) / 2))) ^ (8 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) hn12_le1 h8
            _ = (n : ℝ) ^ (-4 : ℝ) := by
                rw [← Real.rpow_mul hn_pos.le]; norm_num
        · have hs_gt : (Real.log (n : ℝ)) ^ 2 < (s : ℝ) := lt_of_not_ge hs_log
          have hsn4 : sn ^ (4 : ℝ) ≤ 1 := Real.rpow_le_one hsn_pos.le hsn_le1 (by norm_num)
          calc ((1 / 2 : ℝ) * sn ^ (4 : ℝ)) ^ (s : ℝ)
              ≤ ((1 / 2 : ℝ) * 1) ^ (s : ℝ) := by gcongr
            _ = (1 / 2 : ℝ) ^ (s : ℝ) := by rw [mul_one]
            _ ≤ (1 / 2 : ℝ) ^ ((Real.log (n : ℝ)) ^ 2) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs_gt.le
            _ ≤ (n : ℝ) ^ (-4 : ℝ) := hhalf
    have hk0_le : (⌊kZeroParam n⌋₊ : ℝ) ≤ (n : ℝ) := by
      have h1 : (⌊kZeroParam n⌋₊ : ℝ) ≤ kZeroParam n :=
        Nat.floor_le (by rw [kZeroParam_def]; positivity)
      have h2 := (div_lt_iff₀ hn_pos).mp hk0_half
      linarith
    have hs₀_le : (⌊sZeroThreshold c n⌋₊ : ℝ) ≤ (n : ℝ) := by
      have h1 : (⌊sZeroThreshold c n⌋₊ : ℝ) ≤ sZeroThreshold c n :=
        Nat.floor_le (by rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']; positivity)
      have h2 := (div_lt_iff₀ hn_pos).mp hs₀_half
      linarith
    calc (sparseGnp c n).real {G | ¬ _}
        ≤ (sparseGnp c n).real (⋃ k ∈ Finset.Icc 2 ⌊kZeroParam n⌋₊,
            ⋃ s ∈ Finset.Icc 2 ⌊sZeroThreshold c n⌋₊, badPair k s) :=
          measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ ∑ k ∈ Finset.Icc 2 ⌊kZeroParam n⌋₊,
            ∑ s ∈ Finset.Icc 2 ⌊sZeroThreshold c n⌋₊, (sparseGnp c n).real (badPair k s) :=
          (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ _k ∈ Finset.Icc 2 ⌊kZeroParam n⌋₊,
            ∑ _s ∈ Finset.Icc 2 ⌊sZeroThreshold c n⌋₊, (n : ℝ) ^ (-4 : ℝ) :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun s hs ↦ hterm_le k hk s hs
      _ ≤ (n : ℝ) ^ (-2 : ℝ) := by
          have hcard_s : ((Finset.Icc 2 ⌊sZeroThreshold c n⌋₊).card : ℝ) ≤ (n : ℝ) := by
            have hcard :
                (Finset.Icc 2 ⌊sZeroThreshold c n⌋₊).card ≤ ⌊sZeroThreshold c n⌋₊ := by
              rw [Nat.card_Icc]; omega
            exact (Nat.cast_le.mpr hcard).trans hs₀_le
          have hcard_k : ((Finset.Icc 2 ⌊kZeroParam n⌋₊).card : ℝ) ≤ (n : ℝ) := by
            have hcard : (Finset.Icc 2 ⌊kZeroParam n⌋₊).card ≤ ⌊kZeroParam n⌋₊ := by
              rw [Nat.card_Icc]; omega
            exact (Nat.cast_le.mpr hcard).trans hk0_le
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
          calc ((Finset.Icc 2 ⌊kZeroParam n⌋₊).card : ℝ) *
                (((Finset.Icc 2 ⌊sZeroThreshold c n⌋₊).card : ℝ) * (n : ℝ) ^ (-4 : ℝ))
              ≤ (n : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-4 : ℝ)) := by gcongr
            _ = (n : ℝ) ^ (-2 : ℝ) := by
                rw [← mul_assoc, ← sq, ← Real.rpow_natCast (n : ℝ) 2,
                  ← Real.rpow_add hn_pos]; norm_num
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)

/-! ### 2. Lemma 7: Dyadic Type-1 Bound -/

private lemma dyadic_Icc_cover {a M : ℕ} (ha : 1 ≤ a) :
    Finset.Icc a M ⊆
      (Finset.Icc 1 (M + 1)).biUnion fun i ↦
        Finset.Icc (max a (M / 2 ^ i + 1)) (M / 2 ^ (i - 1)) := by
  intro k hk
  obtain ⟨hka, hkM⟩ := Finset.mem_Icc.mp hk
  have hex : ∃ j : ℕ, M / 2 ^ j < k := by
    refine ⟨M + 1, ?_⟩
    have hlt : M < 2 ^ (M + 1) := (Nat.lt_succ_self M).trans Nat.lt_two_pow_self
    rw [Nat.div_eq_of_lt hlt]
    omega
  classical
  let i : ℕ := Nat.find hex
  have hi_lt : M / 2 ^ i < k := Nat.find_spec hex
  have hi_pos : 1 ≤ i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, Nat.div_one] at hi_lt
    omega
  have hi_le : i ≤ M + 1 := Nat.find_min' hex (by
    have hlt : M < 2 ^ (M + 1) := (Nat.lt_succ_self M).trans Nat.lt_two_pow_self
    rw [Nat.div_eq_of_lt hlt]
    omega)
  have hi_prev : k ≤ M / 2 ^ (i - 1) := by
    have hnot := Nat.find_min hex (Nat.sub_lt hi_pos one_pos)
    rw [not_lt] at hnot
    exact hnot
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi_pos, hi_le⟩,
    Finset.mem_Icc.mpr ⟨max_le hka (Nat.succ_le_of_lt hi_lt), hi_prev⟩⟩

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ a ∈ s, ∑ x ∈ g a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha, ← Finset.union_sdiff_self_eq_union,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        (Finset.mem_sdiff.mp hx₂).2 hx₁)]
    have hsdiff : ∑ x ∈ (s.biUnion g) \ g a, f x ≤ ∑ x ∈ s.biUnion g, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ ↦ hf x
    exact add_le_add le_rfl (hsdiff.trans ih)

private lemma eventually_small_k_poly_exp_le_mul {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ((⌊kZeroParam n⌋₊ : ℝ) ^ 3 * (10 * max c 1) ^ ⌊kZeroParam n⌋₊) ≤
        δ * (epsParam n * friezeKaronskiLower n) := by
  set B : ℝ := 10 * max c 1
  have hB_pos : 0 < B := by positivity
  have hB_ge10 : 10 ≤ B := by dsimp only [B]; linarith [le_max_right c 1]
  have hll2_div : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (n : ℝ)) ^ 2 / (Real.log (n : ℝ)) ^ ((3 : ℝ) / 4))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ Real.log y ^ 2 / y) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hrpow : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ ((3 : ℝ) / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hmul : Tendsto (fun n : ℕ ↦ (4 / 3 : ℝ) ^ 2 *
        (Real.log ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 4)) ^ 2 / (Real.log (n : ℝ)) ^ ((3 : ℝ) / 4)))
        atTop (nhds ((4 / 3 : ℝ) ^ 2 * 0)) := tendsto_const_nhds.mul (h0.comp hrpow)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    rw [Real.log_rpow hL_pos]
    ring
  have hlll_big := tendsto_log_log_log_atTop.eventually_ge_atTop (2 * (3 + Real.log B))
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_thetaParam_pos,
    eventually_log_div_log_log_sq_le_eps_fkLower, hlll_big,
    (tendsto_order.mp hll2_div).2 δ hδ] with
    n hn2 hth ⟨hll1, hlll1, hL_epsF⟩ hlll_b hdiv
  set L : ℝ := Real.log (n : ℝ)
  set ℓ : ℝ := Real.log L
  set ℓ₃ : ℝ := Real.log ℓ
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hn2)
  have hk0_nn : 0 ≤ kZeroParam n := by rw [kZeroParam_def]; positivity
  have hth_eq : thetaParam n = 4 * ℓ₃ / ℓ := thetaParam_def n
  have hk0_eq : kZeroParam n = ℓ / (2 * ℓ₃) := by
    rw [kZeroParam_def, epsParam_sq hth.le, hth_eq]
    field_simp [(by linarith : ℓ₃ ≠ 0), (by linarith : ℓ ≠ 0)]
    ring
  have hk0_fl : (⌊kZeroParam n⌋₊ : ℝ) ≤ kZeroParam n := Nat.floor_le hk0_nn
  have hpow3 : (⌊kZeroParam n⌋₊ : ℝ) ^ 3 ≤ Real.exp (3 * kZeroParam n) := by
    have h1 : (⌊kZeroParam n⌋₊ : ℝ) ≤ Real.exp (kZeroParam n) :=
      hk0_fl.trans ((by linarith [Real.add_one_le_exp (kZeroParam n)] :
        kZeroParam n ≤ Real.exp (kZeroParam n)))
    calc (⌊kZeroParam n⌋₊ : ℝ) ^ 3 ≤ (Real.exp (kZeroParam n)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
      _ = Real.exp (3 * kZeroParam n) := by rw [← Real.exp_nat_mul]; push_cast; ring
  have hpowB : B ^ ⌊kZeroParam n⌋₊ ≤ Real.exp (kZeroParam n * Real.log B) := by
    have h1 : B ^ ⌊kZeroParam n⌋₊ = Real.exp ((⌊kZeroParam n⌋₊ : ℝ) * Real.log B) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos, mul_comm]
    rw [h1]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk0_fl
      (Real.log_nonneg (by linarith)))
  have hexp_le : (3 + Real.log B) * kZeroParam n ≤ ℓ / 4 := by
    rw [hk0_eq]
    have hmul : (3 + Real.log B) ≤ ℓ₃ / 2 := by linarith
    calc (3 + Real.log B) * (ℓ / (2 * ℓ₃))
        ≤ (ℓ₃ / 2) * (ℓ / (2 * ℓ₃)) := by gcongr
      _ = ℓ / 4 := by field_simp [(by linarith : ℓ₃ ≠ 0)]; ring
  have hL14 : Real.exp (ℓ / 4) = L ^ ((1 : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos hL_pos, mul_comm]
    congr 1
    ring
  have hδL : (1 / δ) * L ^ ((1 : ℝ) / 4) ≤ L / ℓ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]
    have h1 : ℓ ^ 2 ≤ δ * L ^ ((3 : ℝ) / 4) := (div_lt_iff₀ (by positivity)).mp hdiv |>.le
    calc (1 / δ) * L ^ ((1 : ℝ) / 4) * ℓ ^ 2
        ≤ (1 / δ) * L ^ ((1 : ℝ) / 4) * (δ * L ^ ((3 : ℝ) / 4)) := by gcongr
      _ = L ^ ((1 : ℝ) / 4) * L ^ ((3 : ℝ) / 4) := by field_simp [hδ.ne']
      _ = L ^ ((1 : ℝ) / 4 + (3 : ℝ) / 4) := (Real.rpow_add hL_pos _ _).symm
      _ = L := by norm_num
  have hL_le : L ^ ((1 : ℝ) / 4) ≤ δ * (L / ℓ ^ 2) :=
    calc L ^ ((1 : ℝ) / 4) = δ * ((1 / δ) * L ^ ((1 : ℝ) / 4)) := by
          field_simp [hδ.ne']
      _ ≤ δ * (L / ℓ ^ 2) := mul_le_mul_of_nonneg_left hδL hδ.le
  calc ((⌊kZeroParam n⌋₊ : ℝ) ^ 3 * B ^ ⌊kZeroParam n⌋₊)
      ≤ Real.exp (3 * kZeroParam n) * Real.exp (kZeroParam n * Real.log B) :=
        mul_le_mul hpow3 hpowB (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((3 + Real.log B) * kZeroParam n) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (ℓ / 4) := Real.exp_le_exp.mpr hexp_le
    _ = L ^ ((1 : ℝ) / 4) := hL14
    _ ≤ δ * (L / ℓ ^ 2) := hL_le
    _ ≤ δ * (epsParam n * friezeKaronskiLower n) := by gcongr

private lemma eventually_small_k_poly_exp_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      ((⌊kZeroParam n⌋₊ : ℝ) ^ 3 * (10 * max c 1) ^ ⌊kZeroParam n⌋₊) ≤
        (1 / 2) * (epsParam n * friezeKaronskiLower n) :=
  eventually_small_k_poly_exp_le_mul hc (by norm_num)

/-- **Lemma 7**: w.h.p. $A_1(S) \le 5 \varepsilon \Delta |S|$ for all subsets
$S \subseteq \mathrm{Fin}\,n$ with $|S| \le s_0$. -/
theorem holdsWhp_typeOneSum_le {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      ∀ S : Finset (Fin n), (S.card : ℝ) ≤ sZeroThreshold c n →
        (typeOneSum G S : ℝ) ≤ 5 * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by
  have hall := ((holdsWhp_sum_extCommonNbrCount_interval_le hc).and
    (holdsWhp_extCommonNbrCount_le_small_k hc)).and (holdsWhp_lower_le_maxDeg hc)
  refine hall.mono_eventually ?_
  filter_upwards [eventually_epsParam_pos,
    (tendsto_order.mp tendsto_epsParam_zero).2 (1 / 8 : ℝ) (by norm_num),
    eventually_friezeKaronskiLower_pos,
    eventually_small_k_poly_exp_le hc] with
    n heps heps18 _ hsmall G ⟨⟨h_int, h_sm⟩, h_max⟩ S hSc
  set K₀ : ℕ := ⌊kZeroParam n⌋₊
  set M : ℕ := ⌊epsParam n * (maxDeg G : ℝ)⌋₊
  have hsub : Finset.Icc 2 M ⊆ Finset.Icc 2 K₀ ∪ Finset.Icc (K₀ + 1) M := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 2 K₀) (Finset.Icc (K₀ + 1) M) :=
    Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
  have hsplit : (typeOneSum G S : ℝ) ≤
      (∑ k ∈ Finset.Icc 2 K₀, (extCommonNbrCount G S k : ℝ) * (k : ℝ) ^ 2) +
        (∑ k ∈ Finset.Icc (K₀ + 1) M, (extCommonNbrCount G S k : ℝ) * (k : ℝ) ^ 2) := by
    rw [typeOneSum_def]
    push_cast
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
      (Finset.sum_union hdisj)
  have hpart1 : ∑ k ∈ Finset.Icc 2 K₀, (extCommonNbrCount G S k : ℝ) * (k : ℝ) ^ 2 ≤
      (1 / 2) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by
    set L_n : ℝ := (10 * max c 1) ^ K₀
    have h1 : ∑ k ∈ Finset.Icc 2 K₀, (extCommonNbrCount G S k : ℝ) * (k : ℝ) ^ 2 ≤
        ∑ _k ∈ Finset.Icc 2 K₀, (L_n * (S.card : ℝ)) * (K₀ : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hk_le_k0 : (k : ℝ) ≤ kZeroParam n :=
        (Nat.cast_le.mpr hk_mem.2).trans (Nat.floor_le (by rw [kZeroParam_def]; positivity))
      have hsm := h_sm S hSc k hk_mem.1 hk_le_k0
      have hk_le_K0 : (k : ℝ) ^ 2 ≤ (K₀ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk_mem.2) 2
      exact mul_le_mul hsm hk_le_K0 (by positivity) (by positivity)
    have hcard : ((Finset.Icc 2 K₀).card : ℝ) ≤ (K₀ : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 2 K₀).card ≤ K₀)
    calc ∑ k ∈ Finset.Icc 2 K₀, (extCommonNbrCount G S k : ℝ) * (k : ℝ) ^ 2
        ≤ ((Finset.Icc 2 K₀).card : ℝ) * ((L_n * (S.card : ℝ)) * (K₀ : ℝ) ^ 2) := by
          refine h1.trans_eq ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K₀ : ℝ) * ((L_n * (S.card : ℝ)) * (K₀ : ℝ) ^ 2) := by gcongr
      _ = ((K₀ : ℝ) ^ 3 * L_n) * (S.card : ℝ) := by ring
      _ ≤ ((1 / 2) * (epsParam n * friezeKaronskiLower n)) * (S.card : ℝ) := by
          gcongr
      _ ≤ ((1 / 2) * (epsParam n * (maxDeg G : ℝ))) * (S.card : ℝ) := by gcongr
      _ = (1 / 2) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring
  have hpart2 : ∑ k ∈ Finset.Icc (K₀ + 1) M, (extCommonNbrCount G S k : ℝ) * (k : ℝ) ^ 2 ≤
      (9 / 2) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by
    let a (i : ℕ) : ℕ := max (K₀ + 1) (M / 2 ^ i + 1)
    let b (i : ℕ) : ℕ := M / 2 ^ (i - 1)
    have hblock : ∀ i ∈ Finset.Icc 1 (M + 1),
        ∑ k ∈ Finset.Icc (a i) (b i), (extCommonNbrCount G S k : ℝ) * (k : ℝ) ^ 2 ≤
          4 * (1 + epsParam n) * (M : ℝ) * (S.card : ℝ) * (1 / 2 : ℝ) ^ i := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      by_cases hab : a i ≤ b i
      · have hM_pos : 1 ≤ M := by
          have ha1 : 1 ≤ a i := le_max_of_le_left (Nat.succ_pos K₀)
          have hb1 : 1 ≤ M / 2 ^ (i - 1) := ha1.trans hab
          by_contra h0
          have hM0 : M = 0 := by omega
          simp [hM0] at hb1
        have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        have ha_gt_k0 : kZeroParam n < (a i : ℝ) := by
          have h1 : kZeroParam n < ((K₀ + 1 : ℕ) : ℝ) := by
            push_cast [K₀]; exact Nat.lt_floor_add_one _
          exact h1.trans_le (Nat.cast_le.mpr (le_max_left _ _))
        have hb_le_M : b i ≤ M := Nat.div_le_self M _
        have hint := h_int S hSc (a i) (b i) ha_gt_k0 hab hb_le_M
        have ha_lb : (M : ℝ) / (2 : ℝ) ^ i < (a i : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          have hnat : M < (M / 2 ^ i + 1) * 2 ^ i := by
            rw [add_mul, one_mul]
            exact Nat.lt_div_mul_add (pow_pos (by norm_num : 0 < 2) i)
          have hreal : (M : ℝ) < ((M / 2 ^ i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i := by
            exact_mod_cast hnat
          exact hreal.trans_le (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (le_max_right _ _)) (by positivity))
        have hb_ub : (b i : ℝ) ≤ (M : ℝ) / (2 : ℝ) ^ (i - 1) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self M (2 ^ (i - 1))
        have hba_ratio : (b i : ℝ) ^ 2 / (a i : ℝ) ≤ 4 * (M : ℝ) * (1 / 2 : ℝ) ^ i := by
          have hden_pos : (0 : ℝ) < (M : ℝ) / (2 : ℝ) ^ i := by positivity
          have hi_eq : (i - 1) + 1 = i := by omega
          have hi_pow2 : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
            calc (2 : ℝ) ^ i = (2 : ℝ) ^ ((i - 1) + 1) := congrArg _ hi_eq.symm
              _ = 2 * (2 : ℝ) ^ (i - 1) := pow_succ' _ _
          have hi_pow12 : (1 / 2 : ℝ) ^ i = (1 / 2 : ℝ) * ((2 : ℝ) ^ (i - 1))⁻¹ := by
            calc (1 / 2 : ℝ) ^ i = (1 / 2 : ℝ) ^ ((i - 1) + 1) := congrArg _ hi_eq.symm
              _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (i - 1) := pow_succ' _ _
              _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (i - 1))⁻¹ := by rw [one_div, inv_pow]
          calc (b i : ℝ) ^ 2 / (a i : ℝ)
              ≤ ((M : ℝ) / (2 : ℝ) ^ (i - 1)) ^ 2 / ((M : ℝ) / (2 : ℝ) ^ i) :=
                div_le_div₀ (by positivity)
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) hb_ub 2) hden_pos ha_lb.le
            _ = 4 * (M : ℝ) * (1 / 2 : ℝ) ^ i := by
                rw [hi_pow2, hi_pow12]
                field_simp [hM_rpos.ne']
                ring
        calc ∑ k ∈ Finset.Icc (a i) (b i), (extCommonNbrCount G S k : ℝ) * (k : ℝ) ^ 2
            ≤ ∑ k ∈ Finset.Icc (a i) (b i), (extCommonNbrCount G S k : ℝ) * (b i : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg _)
                  (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) 2) (Nat.cast_nonneg _)
          _ = (b i : ℝ) ^ 2 * ∑ k ∈ Finset.Icc (a i) (b i), (extCommonNbrCount G S k : ℝ) := by
              rw [← Finset.sum_mul, mul_comm]
          _ ≤ (b i : ℝ) ^ 2 * ((1 + epsParam n) * (S.card : ℝ) / (a i : ℝ)) := by gcongr
          _ = ((b i : ℝ) ^ 2 / (a i : ℝ)) * ((1 + epsParam n) * (S.card : ℝ)) := by ring
          _ ≤ (4 * (M : ℝ) * (1 / 2 : ℝ) ^ i) * ((1 + epsParam n) * (S.card : ℝ)) := by
              gcongr
          _ = 4 * (1 + epsParam n) * (M : ℝ) * (S.card : ℝ) * (1 / 2 : ℝ) ^ i := by ring
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        positivity
    have hgeom : ∑ i ∈ Finset.Icc 1 (M + 1), (1 / 2 : ℝ) ^ i ≤ 1 := by
      have h1 : ∑ i ∈ Finset.Icc 1 (M + 1), (1 / 2 : ℝ) ^ i =
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ j := by
        rw [← Nat.succ_eq_add_one, ← Finset.Ico_succ_right_eq_Icc,
          Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [add_comm 1 j, pow_succ']
      have h2 : ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ j =
          2 - 2 * (1 / 2 : ℝ) ^ (M + 1) := by
        induction M + 1 with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      rw [h1, h2]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (M + 1)]
    have hM_le : (M : ℝ) ≤ epsParam n * (maxDeg G : ℝ) :=
      Nat.floor_le (mul_nonneg heps.le (Nat.cast_nonneg _))
    have h92 : 4 * (1 + epsParam n) ≤ 9 / 2 := by linarith [heps18.le]
    calc ∑ k ∈ Finset.Icc (K₀ + 1) M, (extCommonNbrCount G S k : ℝ) * (k : ℝ) ^ 2
        ≤ ∑ k ∈ (Finset.Icc 1 (M + 1)).biUnion (fun i ↦ Finset.Icc (a i) (b i)),
            (extCommonNbrCount G S k : ℝ) * (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (dyadic_Icc_cover (Nat.succ_pos K₀))
            fun _ _ _ ↦ by positivity
      _ ≤ ∑ i ∈ Finset.Icc 1 (M + 1),
            ∑ k ∈ Finset.Icc (a i) (b i), (extCommonNbrCount G S k : ℝ) * (k : ℝ) ^ 2 :=
          sum_biUnion_le_of_nonneg _ _ _ fun _ ↦ by positivity
      _ ≤ ∑ i ∈ Finset.Icc 1 (M + 1),
            4 * (1 + epsParam n) * (M : ℝ) * (S.card : ℝ) * (1 / 2 : ℝ) ^ i :=
          Finset.sum_le_sum hblock
      _ = (4 * (1 + epsParam n) * (M : ℝ) * (S.card : ℝ)) *
            ∑ i ∈ Finset.Icc 1 (M + 1), (1 / 2 : ℝ) ^ i := by rw [← Finset.mul_sum]
      _ ≤ (4 * (1 + epsParam n) * (M : ℝ) * (S.card : ℝ)) * 1 := by gcongr
      _ ≤ (9 / 2) * (epsParam n * (maxDeg G : ℝ)) * (S.card : ℝ) * 1 := by gcongr
      _ = (9 / 2) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring
  linarith

private lemma abel_sum_choose_two {a₀ M : ℕ} (ha₀ : 1 ≤ a₀) (hle : a₀ ≤ M)
    (a : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hsum : ∀ k ∈ Finset.Icc a₀ M, ∑ j ∈ Finset.Icc k M, a j ≤ B / (k : ℝ)) :
    ∑ k ∈ Finset.Icc a₀ M, a k * (k.choose 2 : ℝ) ≤ B * (M : ℝ) := by
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc k M, a j
  let f : ℕ → ℝ := fun k ↦ (k.choose 2 : ℝ)
  have hsub : ∑ k ∈ Finset.Icc a₀ M, a k * f k =
      ∑ k ∈ Finset.Icc a₀ M, S k * f k - ∑ k ∈ Finset.Icc a₀ M, S (k + 1) * f k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
    have hIcc : Finset.Icc k M = insert k (Finset.Icc (k + 1) M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hSk : S k = a k + S (k + 1) := by
      dsimp only [S]; rw [hIcc, Finset.sum_insert (by simp)]
    rw [hSk]; ring
  have hleft : ∑ k ∈ Finset.Icc a₀ M, S k * f k =
      S a₀ * f a₀ + ∑ k ∈ Finset.Icc (a₀ + 1) M, S k * f k := by
    have hIcc : Finset.Icc a₀ M = insert a₀ (Finset.Icc (a₀ + 1) M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
  have hright : ∑ k ∈ Finset.Icc a₀ M, S (k + 1) * f k =
      ∑ k ∈ Finset.Icc (a₀ + 1) M, S k * f (k - 1) := by
    have hIcc : Finset.Icc a₀ M = insert M (Finset.Icc a₀ (M - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M ∉ Finset.Icc a₀ (M - 1) := by simp; omega
    have hSM1 : S (M + 1) = 0 := by simp [S]
    rw [hIcc, Finset.sum_insert hnot, hSM1, zero_mul, zero_add]
    refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, ?_, by simp only [Finset.mem_Icc] at hk; omega⟩)
      (fun k _ ↦ by simp)
    · simp only [Finset.mem_Icc] at hk ⊢; omega
    · simp only [Finset.mem_Icc] at hk ⊢; omega
  have hid : ∑ k ∈ Finset.Icc a₀ M, a k * f k =
      S a₀ * f a₀ + ∑ k ∈ Finset.Icc (a₀ + 1) M, S k * (f k - f (k - 1)) := by
    rw [hsub, hleft, hright]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  have hf_diff : ∀ k : ℕ, 2 ≤ k → f k - f (k - 1) = (k : ℝ) - 1 := fun k hk ↦ by
    dsimp only [f]
    have hk1 : k.choose 2 = k * (k - 1) / 2 := Nat.choose_two_right k
    have hk2 : (k - 1).choose 2 = (k - 1) * (k - 2) / 2 := Nat.choose_two_right (k - 1)
    have hd1 : 2 ∣ k * (k - 1) := by
      have := (Nat.even_mul_succ_self (k - 1)).two_dvd
      rwa [Nat.sub_add_cancel (by omega), mul_comm] at this
    have hd2 : 2 ∣ (k - 1) * (k - 2) := by
      have := (Nat.even_mul_succ_self (k - 2)).two_dvd
      rwa [show k - 2 + 1 = k - 1 by omega, mul_comm] at this
    rw [hk1, hk2, Nat.cast_div hd1 (by norm_num), Nat.cast_div hd2 (by norm_num)]
    have hc1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hc2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [Nat.cast_mul, Nat.cast_mul, hc1, hc2]
    ring
  have hfirst : S a₀ * f a₀ ≤ B * (((a₀ : ℝ) - 1) / 2) := by
    have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀
    have hfa₀ : f a₀ = (a₀ : ℝ) * ((a₀ : ℝ) - 1) / 2 := by
      dsimp only [f]
      rw [Nat.choose_two_right]
      have hd : 2 ∣ a₀ * (a₀ - 1) := by
        have := (Nat.even_mul_succ_self (a₀ - 1)).two_dvd
        rwa [Nat.sub_add_cancel ha₀, mul_comm] at this
      rw [Nat.cast_div hd (by norm_num), Nat.cast_mul, Nat.cast_sub ha₀, Nat.cast_one]
      norm_num
    have hSa₀ : S a₀ ≤ B / (a₀ : ℝ) := hsum a₀ (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)
    calc S a₀ * f a₀ ≤ (B / (a₀ : ℝ)) * f a₀ :=
          mul_le_mul_of_nonneg_right hSa₀ (Nat.cast_nonneg _)
      _ = B * (((a₀ : ℝ) - 1) / 2) := by
          rw [hfa₀]; field_simp [ha₀_pos.ne']
  have htail : ∑ k ∈ Finset.Icc (a₀ + 1) M, S k * (f k - f (k - 1)) ≤
      B * ((M : ℝ) - (a₀ : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Icc (a₀ + 1) M, S k * (f k - f (k - 1)) ≤ B := by
      intro k hk
      have hk_mem := Finset.mem_Icc.mp hk
      have hk2 : 2 ≤ k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        linarith
      have hSk : S k ≤ B / (k : ℝ) := hsum k (Finset.mem_Icc.mpr ⟨by omega, hk_mem.2⟩)
      rw [hf_diff k hk2]
      calc S k * ((k : ℝ) - 1) ≤ (B / (k : ℝ)) * ((k : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hSk hk1_nn
        _ ≤ (B / (k : ℝ)) * (k : ℝ) := by
            gcongr; linarith
        _ = B := by field_simp [hk_pos.ne']
    calc ∑ k ∈ Finset.Icc (a₀ + 1) M, S k * (f k - f (k - 1))
        ≤ ∑ _k ∈ Finset.Icc (a₀ + 1) M, B := Finset.sum_le_sum hterm
      _ = ((Finset.Icc (a₀ + 1) M).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((M - a₀ : ℕ) : ℝ) * B := by
          congr 2; rw [Nat.card_Icc]; omega
      _ = B * ((M : ℝ) - (a₀ : ℝ)) := by
          rw [Nat.cast_sub hle]; ring
  have ha₀_real : (1 : ℝ) ≤ (a₀ : ℝ) := Nat.one_le_cast.mpr ha₀
  calc ∑ k ∈ Finset.Icc a₀ M, a k * (k.choose 2 : ℝ)
      = S a₀ * f a₀ + ∑ k ∈ Finset.Icc (a₀ + 1) M, S k * (f k - f (k - 1)) := hid
    _ ≤ B * (((a₀ : ℝ) - 1) / 2) + B * ((M : ℝ) - (a₀ : ℝ)) := add_le_add hfirst htail
    _ = B * ((M : ℝ) - ((a₀ : ℝ) + 1) / 2) := by ring
    _ ≤ B * (M : ℝ) := by gcongr; linarith

/-- **Tight Type-1 Pair Bound**: w.h.p.
$\sum_{k=2}^{\lfloor \varepsilon \Delta \rfloor} a_{k, S} \binom{k}{2} \le
\frac{5}{4} \varepsilon \Delta |S|$ for all subsets $S \subseteq \mathrm{Fin}\,n$ with
$|S| \le s_0$. -/
theorem holdsWhp_typeOnePairSum_le {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      ∀ S : Finset (Fin n), (S.card : ℝ) ≤ sZeroThreshold c n →
        (typeOnePairSum G S : ℝ) ≤
          (5 / 4 : ℝ) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by
  have hall := ((holdsWhp_sum_extCommonNbrCount_interval_le hc).and
    (holdsWhp_extCommonNbrCount_le_small_k hc)).and (holdsWhp_lower_le_maxDeg hc)
  refine hall.mono_eventually ?_
  filter_upwards [eventually_epsParam_pos,
    (tendsto_order.mp tendsto_epsParam_zero).2 (1 / 8 : ℝ) (by norm_num),
    eventually_friezeKaronskiLower_pos,
    eventually_small_k_poly_exp_le_mul hc (by norm_num : (0 : ℝ) < 1 / 8)] with
    n heps heps18 _ hsmall G ⟨⟨h_int, h_sm⟩, h_max⟩ S hSc
  set K₀ : ℕ := ⌊kZeroParam n⌋₊
  set M : ℕ := ⌊epsParam n * (maxDeg G : ℝ)⌋₊
  have hsub : Finset.Icc 2 M ⊆ Finset.Icc 2 K₀ ∪ Finset.Icc (K₀ + 1) M := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 2 K₀) (Finset.Icc (K₀ + 1) M) :=
    Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
  have hsplit : (typeOnePairSum G S : ℝ) ≤
      (∑ k ∈ Finset.Icc 2 K₀, (extCommonNbrCount G S k : ℝ) * (k.choose 2 : ℝ)) +
        (∑ k ∈ Finset.Icc (K₀ + 1) M, (extCommonNbrCount G S k : ℝ) * (k.choose 2 : ℝ)) := by
    rw [typeOnePairSum_def]
    push_cast
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
      (Finset.sum_union hdisj)
  have hpart1 : ∑ k ∈ Finset.Icc 2 K₀, (extCommonNbrCount G S k : ℝ) * (k.choose 2 : ℝ) ≤
      (1 / 8) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by
    set L_n : ℝ := (10 * max c 1) ^ K₀
    have h1 : ∑ k ∈ Finset.Icc 2 K₀, (extCommonNbrCount G S k : ℝ) * (k.choose 2 : ℝ) ≤
        ∑ _k ∈ Finset.Icc 2 K₀, (L_n * (S.card : ℝ)) * (K₀ : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hk_le_k0 : (k : ℝ) ≤ kZeroParam n :=
        (Nat.cast_le.mpr hk_mem.2).trans (Nat.floor_le (by rw [kZeroParam_def]; positivity))
      have hsm := h_sm S hSc k hk_mem.1 hk_le_k0
      have hk_ch_le : (k.choose 2 : ℝ) ≤ (K₀ : ℝ) ^ 2 := by
        have hnat : k.choose 2 ≤ k ^ 2 := by
          rw [Nat.choose_two_right]
          exact (Nat.div_le_self _ 2).trans
            (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        exact (Nat.cast_le.mpr (hnat.trans (Nat.pow_le_pow_left hk_mem.2 2))).trans_eq
          (Nat.cast_pow K₀ 2)
      exact mul_le_mul hsm hk_ch_le (by positivity) (by positivity)
    have hcard : ((Finset.Icc 2 K₀).card : ℝ) ≤ (K₀ : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 2 K₀).card ≤ K₀)
    calc ∑ k ∈ Finset.Icc 2 K₀, (extCommonNbrCount G S k : ℝ) * (k.choose 2 : ℝ)
        ≤ ((Finset.Icc 2 K₀).card : ℝ) * ((L_n * (S.card : ℝ)) * (K₀ : ℝ) ^ 2) := by
          refine h1.trans_eq ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K₀ : ℝ) * ((L_n * (S.card : ℝ)) * (K₀ : ℝ) ^ 2) := by gcongr
      _ = ((K₀ : ℝ) ^ 3 * L_n) * (S.card : ℝ) := by ring
      _ ≤ ((1 / 8) * (epsParam n * friezeKaronskiLower n)) * (S.card : ℝ) := by gcongr
      _ ≤ ((1 / 8) * (epsParam n * (maxDeg G : ℝ))) * (S.card : ℝ) := by gcongr
      _ = (1 / 8) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring
  have hpart2 : ∑ k ∈ Finset.Icc (K₀ + 1) M, (extCommonNbrCount G S k : ℝ) * (k.choose 2 : ℝ) ≤
      (9 / 8) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by
    by_cases hKM : K₀ + 1 ≤ M
    · have habel := abel_sum_choose_two (Nat.succ_pos K₀) hKM
        (fun k ↦ (extCommonNbrCount G S k : ℝ)) ((1 + epsParam n) * (S.card : ℝ))
        (by positivity) fun k hk ↦ by
          have hk_mem := Finset.mem_Icc.mp hk
          have hk_gt : kZeroParam n < (k : ℝ) := by
            have hlt : kZeroParam n < ((K₀ + 1 : ℕ) : ℝ) := by
              push_cast [K₀]; exact Nat.lt_floor_add_one _
            exact hlt.trans_le (Nat.cast_le.mpr hk_mem.1)
          exact h_int S hSc k M hk_gt hk_mem.2 le_rfl
      have hM_le : (M : ℝ) ≤ epsParam n * (maxDeg G : ℝ) :=
        Nat.floor_le (mul_nonneg heps.le (Nat.cast_nonneg _))
      have h98 : 1 + epsParam n ≤ 9 / 8 := by linarith [heps18.le]
      calc ∑ k ∈ Finset.Icc (K₀ + 1) M, (extCommonNbrCount G S k : ℝ) * (k.choose 2 : ℝ)
          ≤ (1 + epsParam n) * (S.card : ℝ) * (M : ℝ) := habel
        _ ≤ (9 / 8) * (S.card : ℝ) * (epsParam n * (maxDeg G : ℝ)) := by gcongr
        _ = (9 / 8) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      positivity
  linarith

end Papers.arxiv_2312_03563
