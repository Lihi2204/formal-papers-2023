module

/- Source paper attribution (adapted work):
   Adapted from: Davi Castro-Silva, "Quasirandom additive sets and Cayley hypergraphs",
   arXiv:2305.03012 (v1), https://arxiv.org/abs/2305.03012. Copyright (c) 2023 Davi Castro-Silva,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2305_03012.CayleyBase
public import Papers.arxiv_2305_03012.SystemCutContraction

/-!
# Bundled `SystemCut(k, d)` Properties and Polynomial Equivalence of Uniformity and Quasirandomness

This module completes the main theorem of Davi Castro-Silva, *Quasirandom additive sets and Cayley
hypergraphs* (`arXiv:2305.03012v1`), proved entirely under standard Lean axioms:

1. **Terminal system-cut bound and bundled `SystemCut(k, d)` properties**: `systemCut_item2` and
   the bundled 5-part summary `systemCut_properties`.
2. **Polynomial equivalence of set uniformity and Cayley hypergraph quasirandomness**:
   `cayleyUniformExponent`, the quantitative Gowers-by-discrepancy bound
   `realGowersNorm_balancedIndicator_le_two_mul_discrepancy_rpow`, the converse implication
   `isUniformSet_of_isQuasirandomOfOrder_cayleyHypergraph`, and the full equivalence
   `cayleyHypergraph_quasirandom_and_uniform`.
3. **Concrete non-vacuity witness**: `exists_cayleyHypergraph_nonvacuous_witness` on `ZMod 5`
   witnessing both directions of the equivalence for every $d \ge 1$ and $k \ge d + 1$.

## Main declarations

* `Papers.arxiv_2305_03012.systemCut_item2`, `Papers.arxiv_2305_03012.systemCut_properties`.
* `Papers.arxiv_2305_03012.cayleyUniformExponent`,
  `Papers.arxiv_2305_03012.cayleyUniformExponent_def`,
  `Papers.arxiv_2305_03012.cayleyUniformExponent_pos`.
* `Papers.arxiv_2305_03012.realGowersNorm_balancedIndicator_le_two_mul_discrepancy_rpow`.
* `Papers.arxiv_2305_03012.isUniformSet_of_isQuasirandomOfOrder_cayleyHypergraph`.
* `Papers.arxiv_2305_03012.cayleyHypergraph_quasirandom_and_uniform`.
* `Papers.arxiv_2305_03012.exists_cayleyHypergraph_nonvacuous_witness`.

## Source correspondence

* `intro.tex` (`arXiv:2305.03012v1`):
  `Papers.arxiv_2305_03012.cayleyHypergraph_quasirandom_and_uniform`.
* `unif_qsr.tex` (`arXiv:2305.03012v1`):
  * `\label{lem:properties}` (Item 2 and full bundled lemma):
    `Papers.arxiv_2305_03012.systemCut_item2`, `Papers.arxiv_2305_03012.systemCut_properties`.
  * `\label{thm:main}`: `Papers.arxiv_2305_03012.cayleyUniformExponent`,
    `Papers.arxiv_2305_03012.realGowersNorm_balancedIndicator_le_two_mul_discrepancy_rpow`,
    `Papers.arxiv_2305_03012.isUniformSet_of_isQuasirandomOfOrder_cayleyHypergraph`,
    `Papers.arxiv_2305_03012.cayleyHypergraph_quasirandom_and_uniform`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03012

open Finset AddCommGroup
open scoped BigOperators

/-! ### Terminal System-Cut Bound and Bundled Lemma 5 -/

section SystemCutItem2AndFull

/-- Terminal system-cut to Cayley cut-norm bound: for $d + 1 \le k$ and any
$f : G \to \mathbb{R}$,
$\|f\|_{\square(\Phi_{\mathfrak{s_f}})} \le 2^{\binom{k}{d}} \|\Gamma^{(k)}_f\|_{\square^k_d}$. -/
theorem systemCut_item2 {k d : ℕ} (hdk : d + 1 ≤ k)
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    systemCutNorm k (systemCutSeq k d (systemCutStop k d)) f ≤
      (2 : ℝ) ^ (k.choose d) * Hypergraph.cutNorm d (cayleyWeight k f) := by
  classical
  set Φ := systemCutSeq k d (systemCutStop k d)
  set V := systemVars k Φ
  have hΦ_wt : systemWeight k Φ ≤ d := systemWeight_systemCutSeq_stop_le k d
  rw [systemCutNorm_le_iff]
  intro u hu
  let e0 : ↥(baseVars k) ≃ Fin k :=
    (baseVars k).equivFin.trans (Fin.castOrderIso (card_baseVars k)).toEquiv
  let eV : (↥V → G) ≃ (Fin k → G) × (↥(V \ baseVars k) → G) :=
    { toFun x := (fun i ↦ x ⟨(e0.symm i).1, baseVars_subset_systemVars k Φ (e0.symm i).2⟩,
        fun w ↦ x ⟨w.1, (mem_sdiff.mp w.2).1⟩)
      invFun p v :=
        if hv : v.1 ∈ baseVars k then p.1 (e0 ⟨v.1, hv⟩)
        else p.2 ⟨v.1, mem_sdiff.mpr ⟨v.2, hv⟩⟩
      left_inv x := by
        ext v
        by_cases hv : v.1 ∈ baseVars k <;> simp [hv]
      right_inv p := by
        ext
        · simp [(e0.symm _).2]
        · next w =>
          have hv : w.1 ∉ baseVars k := (mem_sdiff.mp w.2).2
          simp [hv] }
  have havg_eq :
      (𝔼 x : ↥V → G, f (evalSubForm V (baseVars k) x) * ∏ φ ∈ Φ, u φ (evalSubForm V φ x)) =
        𝔼 y : ↥(V \ baseVars k) → G,
          𝔼 x₀ : Fin k → G,
            cayleyWeight k f x₀ * ∏ φ ∈ Φ, u φ (evalSubForm V φ (eV.symm (x₀, y))) := by
    rw [← Fintype.expect_equiv eV.symm
      (fun p ↦ f (evalSubForm V (baseVars k) (eV.symm p)) *
        ∏ φ ∈ Φ, u φ (evalSubForm V φ (eV.symm p)))
      (fun x ↦ f (evalSubForm V (baseVars k) x) * ∏ φ ∈ Φ, u φ (evalSubForm V φ x))
      (fun _ ↦ rfl), ← univ_product_univ, expect_product, expect_comm]
    refine expect_congr rfl fun y _ ↦ expect_congr rfl fun x₀ _ ↦ ?_
    have hbase : evalSubForm V (baseVars k) (eV.symm (x₀, y)) = sumOp k x₀ := by
      rw [evalSubForm_eq_evalLinearForm_extend (baseVars_subset_systemVars k Φ),
        evalLinearForm_def, sumOp_def]
      calc
        (∑ v ∈ baseVars k, if hv : v ∈ V then eV.symm (x₀, y) ⟨v, hv⟩ else 0)
            = ∑ v : ↥(baseVars k),
                if hv : v.1 ∈ V then eV.symm (x₀, y) ⟨v.1, hv⟩ else 0 :=
              (sum_coe_sort (baseVars k)
                (fun v ↦ if hv : v ∈ V then eV.symm (x₀, y) ⟨v, hv⟩ else 0)).symm
        _ = ∑ v : ↥(baseVars k), x₀ (e0 v) := by
              refine sum_congr rfl fun v _ ↦ ?_
              have hvV : v.1 ∈ V := baseVars_subset_systemVars k Φ v.2
              rw [dite_eq_left hvV]
              exact dite_eq_left v.2
        _ = ∑ i : Fin k, x₀ i := Fintype.sum_equiv e0 (fun v ↦ x₀ (e0 v)) x₀ fun _ ↦ rfl
    rw [hbase, cayleyWeight_def]
  rw [havg_eq]
  refine expect_le univ_nonempty fun y _ ↦ ?_
  have hchoice : ∀ φ : ↥Φ, ∃ B : {B : Finset (Fin k) // B.card = d},
      ∀ v : ↥(baseVars k), v.1 ∈ φ.1 → e0 v ∈ B.1 := by
    intro φ
    let S₀ : Finset (Fin k) :=
      (Finset.univ.filter fun v : ↥(baseVars k) ↦ v.1 ∈ φ.1).image e0
    have hcard_S₀ : #S₀ ≤ d := by
      refine card_image_le.trans ?_
      have hcard_eq : #(Finset.univ.filter fun v : ↥(baseVars k) ↦ v.1 ∈ φ.1) =
          formWeight k φ.1 := by
        rw [formWeight_def]
        refine card_bij (fun (v : ↥(baseVars k)) _ ↦ v.1) ?_ ?_ ?_
        · intro v hv
          exact mem_inter.mpr ⟨(mem_filter.mp hv).2, v.2⟩
        · intro v₁ _ v₂ _ h
          exact Subtype.ext h
        · intro v hv
          exact ⟨⟨v, (mem_inter.mp hv).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hv).1⟩, rfl⟩
      rw [hcard_eq]
      exact (formWeight_le_systemWeight φ.2).trans hΦ_wt
    obtain ⟨B, hSB, _, hBc⟩ := Finset.exists_subsuperset_card_eq (subset_univ S₀) hcard_S₀
      (by simp; omega)
    exact ⟨⟨B, hBc⟩, fun v hv ↦ hSB (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩)⟩
  choose B_of hB_of using hchoice
  let h : ∀ B : {B : Finset (Fin k) // B.card = d}, (↥B.1 → G) → ℝ := fun B z ↦
    ∏ φ ∈ Φ.attach.filter (fun φ ↦ B_of φ = B),
      if hB : B_of φ = B then
        u φ.1 (
          (∑ v ∈ φ.1.attach.filter (fun v ↦ v.1 ∈ baseVars k),
            if hvb : v.1 ∈ baseVars k then
              z ⟨e0 ⟨v.1, hvb⟩, hB ▸ hB_of φ ⟨v.1, hvb⟩ v.2⟩
            else 0) +
          ∑ v ∈ φ.1.attach.filter (fun v ↦ v.1 ∉ baseVars k),
            if hvb : v.1 ∉ baseVars k then
              y ⟨v.1, mem_sdiff.mpr ⟨subset_systemVars φ.2 v.2, hvb⟩⟩
            else 0)
      else 1
  have hh_bd : ∀ B z, |h B z| ≤ 1 := fun B z ↦ by
    dsimp only [h]
    rw [abs_prod]
    refine prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun φ _ ↦ ?_
    split_ifs
    · exact hu φ.1 φ.2 _
    · norm_num
  have hprod_eq (x₀ : Fin k → G) :
      (∏ φ ∈ Φ, u φ (evalSubForm V φ (eV.symm (x₀, y)))) =
        ∏ B : {B : Finset (Fin k) // B.card = d}, h B (fun j ↦ x₀ j.1) := by
    rw [← prod_attach Φ (fun φ ↦ u φ (evalSubForm V φ (eV.symm (x₀, y))))]
    have hfib := prod_fiberwise (s := Φ.attach) (g := B_of)
      (f := fun φ : ↥Φ ↦ u φ.1 (evalSubForm V φ.1 (eV.symm (x₀, y))))
    rw [← hfib]
    refine prod_congr rfl fun B _ ↦ ?_
    dsimp only [h]
    refine prod_congr rfl fun φ hφ ↦ ?_
    have hB_eq : B_of φ = B := (mem_filter.mp hφ).2
    rw [dite_eq_left hB_eq]
    congr 1
    rw [evalSubForm_eq_evalLinearForm_extend (subset_systemVars φ.2), evalLinearForm_def,
      ← sum_attach φ.1,
      ← sum_filter_add_sum_filter_not (φ.1.attach) (fun v : ↥φ.1 ↦ v.1 ∈ baseVars k)]
    refine congrArg₂ (· + ·) (sum_congr rfl fun v hv ↦ ?_) (sum_congr rfl fun v hv ↦ ?_)
    · have hvb : v.1 ∈ baseVars k := (mem_filter.mp hv).2
      have hvV : v.1 ∈ V := subset_systemVars φ.2 v.2
      rw [dite_eq_left hvb, dite_eq_left hvV]
      dsimp only [eV]
      exact dite_eq_left hvb
    · have hvb : v.1 ∉ baseVars k := (mem_filter.mp hv).2
      have hvV : v.1 ∈ V := subset_systemVars φ.2 v.2
      rw [dite_eq_left hvb, dite_eq_left hvV]
      dsimp only [eV]
      exact dite_eq_right hvb
  simp_rw [hprod_eq]
  exact (le_abs_self _).trans
    (Hypergraph.abs_expect_mul_prod_abs_le_one_le_two_pow_mul_cutNorm d (cayleyWeight k f) h hh_bd)

/-- Bundled 5-part summary of structural and norm-contraction properties for `SystemCut(k, d)`
when $1 \le d$, $d + 1 \le k$, and $f : G \to [-1, 1]$. -/
theorem systemCut_properties {k d : ℕ} (hd : 1 ≤ d) (hdk : d + 1 ≤ k)
    {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℝ} (hf : ∀ z, |f z| ≤ 1) :
    realGowersNorm (d + 1) f ^ (2 ^ (d + 1)) ≤ systemCutNorm k (systemCutSeq k d 1) f ∧
      systemCutNorm k (systemCutSeq k d (systemCutStop k d)) f ≤
        (2 : ℝ) ^ (k.choose d) * Hypergraph.cutNorm d (cayleyWeight k f) ∧
      (∀ s ≥ 1, IsInNormalForm d (insert (baseVars k) (systemCutSeq k d s))) ∧
      (∀ s, 1 ≤ s → s < systemCutStop k d →
        systemCutNorm k (systemCutSeq k d s) f ^ (2 ^ (d + 2)) ≤
          systemCutNorm k (systemCutSeq k d (s + 1)) f) ∧
      systemCutStop k d < (2 * d + 2) ^ k :=
  ⟨systemCut_item1 hdk hf,
   systemCut_item2 hdk f,
   fun _ hs ↦ systemCut_item3 hdk hs,
   fun _ hs hstop ↦ systemCut_item4 hd hdk hs hstop hf,
   systemCut_item5 hd⟩

end SystemCutItem2AndFull

/-! ### Polynomial Equivalence of Additive Uniformity and Cayley Quasirandomness -/

section MainTheorem

/-- Polynomial equivalence exponent $c_{k, d} = 2^{-(d+2)(2d+2)^k}$ relating $U^{d+1}$-uniformity
and order-$d$ Cayley hypergraph quasirandomness. -/
noncomputable def cayleyUniformExponent (k d : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(((d + 2) * (2 * d + 2) ^ k : ℕ) : ℝ))

/-- Definitional unfolding of `cayleyUniformExponent`. -/
lemma cayleyUniformExponent_def (k d : ℕ) :
    cayleyUniformExponent k d = (2 : ℝ) ^ (-(((d + 2) * (2 * d + 2) ^ k : ℕ) : ℝ)) := by rfl

/-- Positivity of `cayleyUniformExponent`. -/
lemma cayleyUniformExponent_pos (k d : ℕ) : 0 < cayleyUniformExponent k d := by
  rw [cayleyUniformExponent_def]
  positivity

/-- Quantitative Gowers-by-discrepancy bound for Cayley hypergraphs: for $1 \le d$, $d + 1 \le k$,
and any subset $A \subseteq G$,
$\|A - \delta\|_{U^{d+1}} \le 2\,(\mathrm{disc}_d(\Gamma^{(k)}_A))^{c_{k, d}}$. -/
theorem realGowersNorm_balancedIndicator_le_two_mul_discrepancy_rpow {d k : ℕ} (hd : 1 ≤ d)
    (hk : d + 1 ≤ k) {G : Type*} [AddCommGroup G] [Fintype G] (A : Set G) :
    realGowersNorm (d + 1) (balancedIndicator A) ≤
      2 * (cayleyHypergraph k A).discrepancy d ^ cayleyUniformExponent k d := by
  have hne : Nonempty G := ⟨0⟩
  let f := balancedIndicator A
  have hf : ∀ z, |f z| ≤ 1 := abs_balancedIndicator_le_one A
  have hprop := systemCut_properties hd hk hf
  set sf := systemCutStop k d
  have hiter :
      ∀ s, 1 ≤ s → s ≤ sf →
        realGowersNorm (d + 1) f ^ (2 ^ (d + 1) * 2 ^ ((d + 2) * (s - 1))) ≤
          systemCutNorm k (systemCutSeq k d s) f := by
    intro s hs1 hssf
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs1
    induction m with
    | zero =>
      simp [hprop.1]
    | succ m ih =>
      have hs_lt : 1 + m < sf := by omega
      have hih := ih (by omega) (by omega)
      have hstep := hprop.2.2.2.1 (1 + m) (by omega) hs_lt
      have hnorm_nonneg : 0 ≤ realGowersNorm (d + 1) f :=
        realGowersNorm_nonneg (Nat.le_add_left 1 d) f
      have hpow := pow_le_pow_left₀ (pow_nonneg hnorm_nonneg _) hih (2 ^ (d + 2))
      rw [← pow_mul] at hpow
      refine le_trans ?_ (hpow.trans hstep)
      have hexp :
          2 ^ (d + 1) * 2 ^ ((d + 2) * (1 + (m + 1) - 1)) =
            2 ^ (d + 1) * 2 ^ ((d + 2) * (1 + m - 1)) * 2 ^ (d + 2) := by
        rw [show 1 + (m + 1) - 1 = (1 + m - 1) + 1 by omega, mul_add, mul_one, pow_add]
        ring
      rw [hexp]
  have hsf_pos : 1 ≤ sf := systemCutStop_pos hk
  have hchain := (hiter sf hsf_pos le_rfl).trans hprop.2.1
  rw [discrepancy_cayleyHypergraph (by omega : 1 ≤ k) d A]
  set disc := Hypergraph.cutNorm d (cayleyWeight k f)
  have hdisc_nonneg : 0 ≤ disc := Hypergraph.cutNorm_nonneg d _
  have hu_le_one : realGowersNorm (d + 1) f ≤ 1 :=
    realGowersNorm_le_one_of_abs_le_one (Nat.le_add_left 1 d) hf
  have hu_nonneg : 0 ≤ realGowersNorm (d + 1) f :=
    realGowersNorm_nonneg (Nat.le_add_left 1 d) f
  have hexp_le : d + 1 + (d + 2) * (sf - 1) ≤ (d + 2) * (2 * d + 2) ^ k := by
    have hsf_lt : sf < (2 * d + 2) ^ k := hprop.2.2.2.2
    calc
      d + 1 + (d + 2) * (sf - 1)
          ≤ (d + 2) + (d + 2) * (sf - 1) := by omega
      _ = (d + 2) * sf := by
            rw [← mul_one_add (d + 2) (sf - 1), Nat.add_sub_cancel' hsf_pos]
      _ ≤ (d + 2) * (2 * d + 2) ^ k := Nat.mul_le_mul_left (d + 2) hsf_lt.le
  set N := (d + 2) * (2 * d + 2) ^ k
  have hpow_mono :
      realGowersNorm (d + 1) f ^ (2 ^ N) ≤
        realGowersNorm (d + 1) f ^ (2 ^ (d + 1) * 2 ^ ((d + 2) * (sf - 1))) := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hu_nonneg hu_le_one
      (Nat.pow_le_pow_right two_pos hexp_le)
  have hfinal_pow : realGowersNorm (d + 1) f ^ (2 ^ N) ≤ (2 : ℝ) ^ (k.choose d) * disc :=
    hpow_mono.trans hchain
  have hchoose_le_powN : k.choose d ≤ 2 ^ N := by
    have hbin : k.choose d ≤ 2 ^ k := by
      rw [← Nat.sum_range_choose k]
      by_cases hdk_le : d ≤ k
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hdk_le)]; exact Nat.zero_le _
    have hk_le_N : k ≤ N := by
      have hk_pow : k < 2 ^ k := Nat.lt_two_pow_self
      have h2_le_B : 2 ^ k ≤ (2 * d + 2) ^ k := Nat.pow_le_pow_left (by omega) k
      have hB_le_N : (2 * d + 2) ^ k ≤ N := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    exact hbin.trans (Nat.pow_le_pow_right two_pos hk_le_N)
  have hpow_bound : realGowersNorm (d + 1) f ^ (2 ^ N) ≤ (2 : ℝ) ^ (2 ^ N) * disc :=
    hfinal_pow.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hchoose_le_powN) hdisc_nonneg)
  have h2N_pos : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (pow_nonneg hu_nonneg _) hpow_bound
    (inv_nonneg.mpr h2N_pos.le)
  rw [Real.pow_rpow_inv_natCast hu_nonneg (pow_ne_zero N two_ne_zero),
    Real.mul_rpow (by positivity) hdisc_nonneg,
    Real.pow_rpow_inv_natCast (by norm_num) (pow_ne_zero N two_ne_zero)] at hrpow
  have hrpow_exp : (((2 ^ N : ℕ) : ℝ)⁻¹) = cayleyUniformExponent k d := by
    rw [cayleyUniformExponent_def, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by norm_num),
      ← Real.rpow_natCast]
  rwa [hrpow_exp] at hrpow

/-- Converse quasirandomness-to-uniformity implication: if $\Gamma^{(k)}_A$ is
$\varepsilon$-quasirandom of order $d \ge 1$ for some $k \ge d + 1$, then $A$ is
$2\varepsilon^{c_{k, d}}$-uniform of degree $d$. -/
theorem isUniformSet_of_isQuasirandomOfOrder_cayleyHypergraph {d k : ℕ} (hd : 1 ≤ d)
    (hk : d + 1 ≤ k) {ε : ℝ} {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Set G} (hΓ : (cayleyHypergraph k A).IsQuasirandomOfOrder d ε) :
    IsUniformSet d (2 * ε ^ cayleyUniformExponent k d) A := by
  rw [isUniformSet_iff]
  have hdisc := (Hypergraph.SymUniform.isQuasirandomOfOrder_iff d ε _).mp hΓ
  have hr := Real.rpow_le_rpow (Hypergraph.SymUniform.discrepancy_nonneg d _) hdisc
    (cayleyUniformExponent_pos k d).le
  exact (realGowersNorm_balancedIndicator_le_two_mul_discrepancy_rpow hd hk A).trans
    (mul_le_mul_of_nonneg_left hr zero_le_two)

/-- Polynomial equivalence between degree-$d$ additive uniformity of $A \subseteq G$ and order-$d$
hypergraph quasirandomness of its Cayley $k$-graphs $\Gamma^{(k)}_A$ for $d \ge 1$. -/
theorem cayleyHypergraph_quasirandom_and_uniform {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Set G) :
    (IsUniformSet d ε A → ∀ k ≥ d + 1, (cayleyHypergraph k A).IsQuasirandomOfOrder d ε) ∧
      (∀ k ≥ d + 1, (cayleyHypergraph k A).IsQuasirandomOfOrder d ε →
        IsUniformSet d (2 * ε ^ cayleyUniformExponent k d) A) :=
  ⟨fun hA _ hk ↦ isQuasirandomOfOrder_cayleyHypergraph_of_isUniformSet hd hA hk,
   fun _ hk hΓ ↦ isUniformSet_of_isQuasirandomOfOrder_cayleyHypergraph hd hk hΓ⟩

end MainTheorem

/-! ### Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness for `cayleyHypergraph_quasirandom_and_uniform`:
on $G = \mathbb{Z}/5\mathbb{Z}$ with $A = \{0, 1\}$ and $\varepsilon = 3 / 5 \in (0, 1)$, $A$ is a
non-trivial, non-coset subset with density $2 / 5$ and strictly positive $U^{d+1}$-norm
$0 < \|A - \delta\|_{U^{d+1}} \le 3 / 5$, witnessing both directions of the equivalence for every
$d \ge 1$ and $k \ge d + 1$. -/
theorem exists_cayleyHypergraph_nonvacuous_witness {d k : ℕ} (hd : 1 ≤ d) (hk : d + 1 ≤ k) :
    let A : Set (ZMod 5) := {0, 1}
    let ε : ℝ := 3 / 5
    ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      setDensity A = 2 / 5 ∧
      0 < realGowersNorm (d + 1) (balancedIndicator A) ∧
      IsUniformSet d ε A ∧
      (cayleyHypergraph k A).IsQuasirandomOfOrder d ε ∧
      IsUniformSet d (2 * ε ^ cayleyUniformExponent k d) A := by
  let A : Set (ZMod 5) := {0, 1}
  let ε : ℝ := 3 / 5
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [ε]
  have hcardA : Nat.card A = 2 := by
    have hfin : (Finset.univ.filter fun x : ZMod 5 ↦ x ∈ A) = {0, 1} := by
      ext x
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff,
        Finset.mem_insert, Finset.mem_singleton, A]
    have hc : Fintype.card A = #(Finset.univ.filter fun x : ZMod 5 ↦ x ∈ A) :=
      Fintype.card_ofFinset (Finset.univ.filter fun x : ZMod 5 ↦ x ∈ A) (by simp)
    rw [Nat.card_eq_fintype_card, hc, hfin]
    decide
  have hdens : setDensity A = 2 / 5 := by
    rw [setDensity_def, hcardA, ZMod.card]
    norm_num
  have hbal_le : ∀ x : ZMod 5, |balancedIndicator A x| ≤ 3 / 5 := fun x ↦ by
    rw [balancedIndicator_apply, hdens]
    by_cases hx : x ∈ A
    · rw [setIndicator_of_mem hx]; norm_num
    · rw [setIndicator_of_notMem hx]; norm_num
  have hbal_ne : balancedIndicator A ≠ 0 := by
    intro h0
    have hval := congrFun h0 (0 : ZMod 5)
    rw [balancedIndicator_apply,
      setIndicator_of_mem (by simp [A] : (0 : ZMod 5) ∈ A), hdens] at hval
    norm_num at hval
  have hnorm_pos : 0 < realGowersNorm (d + 1) (balancedIndicator A) := by
    have hne0 : realGowersNorm (d + 1) (balancedIndicator A) ≠ 0 :=
      mt (realGowersNorm_eq_zero_iff (by omega)).mp hbal_ne
    exact lt_of_le_of_ne (realGowersNorm_nonneg (by omega) _) hne0.symm
  have hUnif : IsUniformSet d ε A := by
    rw [isUniformSet_iff, realGowersNorm_def]
    have hdiag_le :
        realGowersDiag (d + 1) (balancedIndicator A) ≤
          (3 / 5 : ℝ) ^ (2 ^ (d + 1)) := by
      rw [realGowersDiag_def]
      refine Finset.expect_le Finset.univ_nonempty fun x _ ↦
        Finset.expect_le Finset.univ_nonempty fun h _ ↦ (le_abs_self _).trans ?_
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun ω _ ↦ hbal_le _).trans_eq (by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool])
    have hr := Real.rpow_le_rpow (realGowersDiag_nonneg (by omega) _) hdiag_le
      (by positivity : (0 : ℝ) ≤ 1 / (2 ^ (d + 1) : ℝ))
    refine hr.trans_eq ?_
    have hcast : ((2 ^ (d + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (d + 1) := by push_cast; rfl
    rw [one_div, ← hcast]
    exact Real.pow_rpow_inv_natCast (by norm_num) (pow_ne_zero (d + 1) two_ne_zero)
  have hMain := cayleyHypergraph_quasirandom_and_uniform hd (ε := ε) A
  have hQuasi : (cayleyHypergraph k A).IsQuasirandomOfOrder d ε :=
    hMain.1 hUnif k hk
  have hUnifBack : IsUniformSet d (2 * ε ^ cayleyUniformExponent k d) A :=
    hMain.2 k hk hQuasi
  exact ⟨hε, hdens, hnorm_pos, hUnif, hQuasi, hUnifBack⟩

end NonVacuityWitness

end Papers.arxiv_2305_03012
