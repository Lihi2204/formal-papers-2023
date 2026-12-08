module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.ExtendedNullstellensatz

import Papers.arxiv_2301_10617.Systems
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary-Tree Pebbling Lower Bound and Accuracy-1 `UENS` Degree Collapse

This module supplies the two core ingredients for `SimulationObstruction`:

1. **`uens_h1_to_ns_two_deg`**: Over $\mathbb{F}_2$, any accuracy-$1$ `UENS` refutation of degree
   $D$ of a Boolean-axiom system $\mathcal{F}$ collapses to an ordinary `NS` refutation of
   $\mathcal{F}$ of degree at most $2 D$.
2. **`patersonHewittDesign`**: For any tree height $H$ and degree $D < H + 1$, constructs a
   degree-$D$ `Design` over $\mathbb{F}_2$ for the binary-tree implication system `binF H` via the
   Paterson–Hewitt black pebbling invariant (`ReachableFromEmpty`).

## Main declarations

- `Papers.arxiv_2301_10617.uens_h1_to_ns_two_deg`.
- `Papers.arxiv_2301_10617.BinNode`, `Papers.arxiv_2301_10617.rootNode`,
  `Papers.arxiv_2301_10617.leftChild`, `Papers.arxiv_2301_10617.rightChild`,
  `Papers.arxiv_2301_10617.nodeAxiom`, `Papers.arxiv_2301_10617.binF`,
  `Papers.arxiv_2301_10617.binF_hasBooleanAxioms`,
  `Papers.arxiv_2301_10617.patersonHewittDesign`.

## Source correspondence

- `main.tex` (Corollary 2.6, `main.tex:358–362`):
  supporting collapse and lower-bound constructions for `errata_ens_to_uens_requires_card_bound`
  in `SimulationObstruction.lean`.

## Formalization Notes

- Supports `errata_ens_to_uens_requires_card_bound` (showing fixed-accuracy simulation at degree
  $O(p d)$ in Corollary 2.6 fails without $|\mathcal{E}| < e^{h / p}$).
-/

public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section UensAccuracyOneToNS

private lemma zmod_two_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact False.elim (hc rfl)
  · rfl

private lemma evalRight_congr_vars_local {R : Type*} [CommRing R] {σ τ : Type*}
    {b₁ b₂ : τ → R} {f : MvPolynomial (σ ⊕ τ) R}
    (h : ∀ r : τ, Sum.inr r ∈ f.vars → b₁ r = b₂ r) :
    evalRight (σ := σ) b₁ f = evalRight (σ := σ) b₂ f := by
  apply MvPolynomial.hom_congr_vars (by ext; simp) _ rfl
  rintro (x | r) _
  · intro _; simp [evalRight_X_inl]
  · intro hx; simp [evalRight_X_inr, h r hx]

private lemma eval_congr_vars_local {R : Type*} [CommRing R] {σ : Type*}
    {v₁ v₂ : σ → R} {f : MvPolynomial σ R}
    (h : ∀ z : σ, z ∈ f.vars → v₁ z = v₂ z) :
    MvPolynomial.eval v₁ f = MvPolynomial.eval v₂ f := by
  classical
  apply MvPolynomial.hom_congr_vars (by ext; simp) _ rfl
  intro z hz _
  simp [h z hz]

private lemma sum_sq_zmod2 {σ α : Type*} (s : Finset α)
    (f : α → MvPolynomial σ (ZMod 2)) :
    (∑ a ∈ s, f a) ^ 2 = ∑ a ∈ s, (f a) ^ 2 := by
  classical
  have h2 : (2 : MvPolynomial σ (ZMod 2)) = 0 := by
    rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial σ (ZMod 2)) 2]
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [hz, map_zero]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    calc (f a + ∑ x ∈ t, f x) ^ 2
        = (f a) ^ 2 + 2 * (f a * ∑ x ∈ t, f x) + (∑ x ∈ t, f x) ^ 2 := by ring
      _ = (f a) ^ 2 + (∑ x ∈ t, f x) ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma monom_sq_sub_self_decomp {σ : Type*} :
    ∀ (k : ℕ) (m : σ →₀ ℕ), m.sum (fun _ e ↦ e) = k →
      ∃ (S : Finset σ) (c : σ → MvPolynomial σ (ZMod 2)),
        (MvPolynomial.monomial m (1 : ZMod 2)) ^ 2 - MvPolynomial.monomial m 1 =
          ∑ x ∈ S, c x * booleanAxiom x ∧
        ∀ x ∈ S, (c x * booleanAxiom x).totalDegree ≤ 2 * k := by
  classical
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by
      ext x
      by_contra hx
      have hmem : x ∈ m.support := Finsupp.mem_support_iff.mpr hx
      have hzero : ∀ y ∈ m.support, m y = 0 := (Finset.sum_eq_zero_iff).mp hm
      exact hx (hzero x hmem)
    subst hm0
    refine ⟨∅, fun _ ↦ 0, ?_, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    simp
  | succ k ih =>
    intro m hm
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0, Finsupp.sum_zero_index] at hm
      omega
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
    have hmx : 0 < m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    let m₁ : σ →₀ ℕ := m - Finsupp.single x 1
    have hm_eq : Finsupp.single x 1 + m₁ = m := by
      ext y
      by_cases hy : y = x
      · subst hy; simp only [m₁, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · simp [m₁, Ne.symm hy]
    have hm₁_sum : m₁.sum (fun _ e ↦ e) = k := by
      have hadd : (Finsupp.single x 1 + m₁).sum (fun _ e ↦ e) =
          (Finsupp.single x 1).sum (fun _ e ↦ e) + m₁.sum (fun _ e ↦ e) :=
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [hm_eq, hm, Finsupp.sum_single_index rfl] at hadd
      omega
    obtain ⟨S₁, c₁, hc₁_eq, hc₁_deg⟩ := ih m₁ hm₁_sum
    let M₁ : MvPolynomial σ (ZMod 2) := MvPolynomial.monomial m₁ 1
    have hM_eq : MvPolynomial.monomial m (1 : ZMod 2) = MvPolynomial.X x * M₁ := by
      rw [← hm_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    have hM₁_deg : M₁.totalDegree ≤ k :=
      (MvPolynomial.totalDegree_monomial_le m₁ (1 : ZMod 2)).trans hm₁_sum.le
    have hX_deg : (MvPolynomial.X x : MvPolynomial σ (ZMod 2)).totalDegree ≤ 1 := by
      simp
    have hbool_deg : (booleanAxiom x : MvPolynomial σ (ZMod 2)).totalDegree ≤ 2 := by
      rw [booleanAxiom_def]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hX_deg.trans (by decide)))
      exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    refine ⟨insert x S₁,
      fun y ↦ (if y = x then M₁ ^ 2 else 0) + (if y ∈ S₁ then MvPolynomial.X x * c₁ y else 0),
      ?_, ?_⟩
    · rw [hM_eq]
      have hid : (MvPolynomial.X x * M₁) ^ 2 - MvPolynomial.X x * M₁ =
          M₁ ^ 2 * booleanAxiom x + MvPolynomial.X x * (M₁ ^ 2 - M₁) := by
        rw [booleanAxiom_def]; ring
      rw [hid, hc₁_eq, Finset.mul_sum]
      have hsplit : (∑ y ∈ insert x S₁,
            ((if y = x then M₁ ^ 2 else 0) +
              (if y ∈ S₁ then MvPolynomial.X x * c₁ y else 0)) * booleanAxiom y) =
          (∑ y ∈ insert x S₁, if y = x then M₁ ^ 2 * booleanAxiom x else 0) +
            ∑ y ∈ insert x S₁,
              if y ∈ S₁ then MvPolynomial.X x * (c₁ y * booleanAxiom y) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hyx : y = x <;> by_cases hyS : y ∈ S₁ <;> simp [hyx, hyS, add_mul, mul_assoc]
      rw [hsplit, Finset.sum_ite_eq' (insert x S₁) x (fun _ ↦ M₁ ^ 2 * booleanAxiom x),
        ite_eq_left (Finset.mem_insert_self x S₁)]
      congr 1
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.subset_insert x S₁)]
    · intro y _
      have hterm_eq :
          ((if y = x then M₁ ^ 2 else 0) +
            (if y ∈ S₁ then MvPolynomial.X x * c₁ y else 0)) * booleanAxiom y =
          (if y = x then M₁ ^ 2 * booleanAxiom x else 0) +
            (if y ∈ S₁ then MvPolynomial.X x * (c₁ y * booleanAxiom y) else 0) := by
        by_cases hyx : y = x <;> by_cases hyS : y ∈ S₁ <;> simp [hyx, hyS, add_mul, mul_assoc]
      rw [hterm_eq]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · split_ifs
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h2 : (M₁ ^ 2).totalDegree ≤ 2 * k :=
            (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hM₁_deg)
          omega
        · simp
      · split_ifs with hyS
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 := hc₁_deg y hyS
          omega
        · simp

private lemma bool_sq_sub_self_decomp {σ : Type*} (g : MvPolynomial σ (ZMod 2)) :
    ∃ (S : Finset σ) (c : σ → MvPolynomial σ (ZMod 2)),
      g ^ 2 - g = ∑ x ∈ S, c x * booleanAxiom x ∧
      ∀ x ∈ S, (c x * booleanAxiom x).totalDegree ≤ 2 * g.totalDegree := by
  classical
  have hg_sum : g = ∑ m ∈ g.support, MvPolynomial.monomial m (1 : ZMod 2) := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [zmod_two_eq_one_of_ne_zero (MvPolynomial.mem_support_iff.mp hm)]
  have hg_diff : g ^ 2 - g = ∑ m ∈ g.support,
      ((MvPolynomial.monomial m (1 : ZMod 2)) ^ 2 - MvPolynomial.monomial m 1) := by
    conv_lhs => rw [hg_sum, sum_sq_zmod2, ← Finset.sum_sub_distrib]
  let S_m (m : σ →₀ ℕ) := Classical.choose (monom_sq_sub_self_decomp (m.sum fun _ e ↦ e) m rfl)
  let c_m (m : σ →₀ ℕ) :=
    Classical.choose (Classical.choose_spec (monom_sq_sub_self_decomp (m.sum fun _ e ↦ e) m rfl))
  have hS_spec (m : σ →₀ ℕ) :
      (MvPolynomial.monomial m (1 : ZMod 2)) ^ 2 - MvPolynomial.monomial m 1 =
        ∑ x ∈ S_m m, c_m m x * booleanAxiom x ∧
      ∀ x ∈ S_m m, (c_m m x * booleanAxiom x).totalDegree ≤ 2 * (m.sum fun _ e ↦ e) :=
    Classical.choose_spec
      (Classical.choose_spec (monom_sq_sub_self_decomp (m.sum fun _ e ↦ e) m rfl))
  refine ⟨g.support.biUnion S_m,
    fun x ↦ ∑ m ∈ g.support, if x ∈ S_m m then c_m m x else 0, ?_, ?_⟩
  · rw [hg_diff]
    simp_rw [(hS_spec _).1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsub : S_m m ⊆ g.support.biUnion S_m := Finset.subset_biUnion_of_mem S_m hm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_left hx]
    · intro x _ hx; rw [ite_eq_right hx, zero_mul]
  · intro x _
    rw [Finset.sum_mul]
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
    split_ifs with hxm
    · exact ((hS_spec m).2 x hxm).trans
        (Nat.mul_le_mul_left 2 (MvPolynomial.le_totalDegree hm))
    · simp

/-- Over $\mathbb{F}_2$, any accuracy-$1$ `UENSRefutation` of degree $D$ of a Boolean-axiom system
`F` can be eliminated in favor of an ordinary `NSRefutation` of `F` of degree at most $2 D$. -/
theorem uens_h1_to_ns_two_deg {σ τ' : Type*}
    {F : Finset (MvPolynomial σ (ZMod 2))} (hbool : HasBooleanAxioms F)
    (pf' : UENSRefutation 2 τ' F) (hacc : pf'.accuracy = 1) :
    ∃ ref : NSRefutation F, ref.degree ≤ 2 * pf'.degree := by
  classical
  let F' : Finset (MvPolynomial (σ ⊕ τ') (ZMod 2)) := F.image (MvPolynomial.rename Sum.inl)
  let E_set : Finset (MvPolynomial (σ ⊕ τ') (ZMod 2)) :=
    (pf'.extPolys.map UnstructuredExtPoly.poly).toFinset
  let R_ax : Finset (MvPolynomial (σ ⊕ τ') (ZMod 2)) := extFieldAxioms 2 pf'.extVars
  let D : ℕ := pf'.degree
  have hE_lt2 : E_set.card < 2 := by
    have hexp_lt2 : Real.exp ((1 : ℝ) / 2) < 2 := by
      have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
      have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) < 1 := by
        calc (1 / 2 : ℝ) * Real.exp (1 / 2) < Real.exp (-1 / 2) * Real.exp (1 / 2) :=
              mul_lt_mul_of_pos_right hhalf (Real.exp_pos _)
          _ = Real.exp (-1 / 2 + 1 / 2) := (Real.exp_add _ _).symm
          _ = 1 := by norm_num
      linarith
    have hE_eq : E_set =
        (let _ := Classical.decEq (MvPolynomial (σ ⊕ τ') (ZMod 2))
         (pf'.extPolys.map UnstructuredExtPoly.poly).toFinset) := by
      ext x; simp only [E_set, List.mem_toFinset]
    have hlt' :
        ((let _ := Classical.decEq (MvPolynomial (σ ⊕ τ') (ZMod 2))
          (pf'.extPolys.map UnstructuredExtPoly.poly).toFinset).card : ℝ) <
          Real.exp ((pf'.accuracy : ℝ) / ((2 : ℕ) : ℝ)) := pf'.card_lt_exp
    rw [← hE_eq] at hlt'
    have hlt : (E_set.card : ℝ) < Real.exp ((1 : ℝ) / 2) := by
      simpa [hacc] using hlt'
    have hlt2 : (E_set.card : ℝ) < (2 : ℕ) := by
      simpa using hlt.trans hexp_lt2
    exact Nat.cast_lt.mp hlt2
  have hb0_kill : ∀ (b : τ' → ZMod 2), ∀ q ∈ R_ax,
      evalRight (σ := σ) b q = 0 := by
    intro b q hq
    obtain ⟨r, _, rfl⟩ := mem_extFieldAxioms_iff.mp hq
    rw [fieldAxiom_def, map_sub, map_pow, evalRight_X_inr]
    have h2 : b r ^ 2 - b r = 0 := by rw [ZMod.pow_card, sub_self]
    rw [← map_pow, ← map_sub, h2, map_zero]
  have ns_of_coeff_zero : ∀ (hkill : ∀ q ∈ E_set, pf'.refutation.coeff q * q = 0),
      ∃ ref : NSRefutation F, ref.degree ≤ 2 * D := by
    intro hkill
    let b0 : τ' → ZMod 2 := fun _ ↦ 0
    refine ⟨{
      coeff := fun f ↦ evalRight b0 (pf'.refutation.coeff (MvPolynomial.rename Sum.inl f))
      sum_eq_one := by
        have hsum1 := congrArg (evalRight (σ := σ) b0) pf'.refutation.sum_eq_one
        simp only [map_one, map_sum] at hsum1
        have hS_all : F' ∪ E_set ∪ R_ax = F' ∪ ((E_set ∪ R_ax) \ F') := by
          rw [Finset.union_assoc, Finset.union_sdiff_self_eq_union]
        have hsum_all :
            ∑ q ∈ F' ∪ E_set ∪ R_ax, evalRight b0 (pf'.refutation.coeff q * q) = 1 := by
          convert hsum1
        rw [hS_all, Finset.sum_union
          (Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 hx)] at hsum_all
        have hrest : ∑ q ∈ (E_set ∪ R_ax) \ F', evalRight b0 (pf'.refutation.coeff q * q) = 0 := by
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hq).1 with hE | hR
          · rw [hkill q hE, map_zero]
          · rw [map_mul, hb0_kill b0 q hR, mul_zero]
        rw [hrest, add_zero] at hsum_all
        have himg : ∑ q ∈ F', evalRight b0 (pf'.refutation.coeff q * q) =
            ∑ f ∈ F, evalRight b0 (pf'.refutation.coeff (MvPolynomial.rename Sum.inl f)) * f := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦
            MvPolynomial.rename_injective _ Sum.inl_injective h)]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [map_mul, evalRight_rename_inl]
        rwa [← himg]
    }, ?_⟩
    rw [NSRefutation.degree_le_iff]
    intro f hf
    have hq_mem : MvPolynomial.rename Sum.inl f ∈ F' ∪ E_set ∪ R_ax :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))
    have hd1 :
        (evalRight b0 (pf'.refutation.coeff (MvPolynomial.rename Sum.inl f)) * f).totalDegree ≤
          D := by
      have heq : evalRight b0 (pf'.refutation.coeff (MvPolynomial.rename Sum.inl f)) * f =
          evalRight b0 (pf'.refutation.coeff (MvPolynomial.rename Sum.inl f) *
            MvPolynomial.rename Sum.inl f) := by
        rw [map_mul, evalRight_rename_inl]
      rw [heq]
      exact (totalDegree_evalRight_le b0 _).trans
        (pf'.refutation.totalDegree_coeff_mul_le (by convert hq_mem))
    exact hd1.trans (Nat.le_mul_of_pos_left D (by decide))
  by_cases hE_empty : E_set = ∅
  · exact ns_of_coeff_zero fun q hq ↦
      False.elim (by rw [hE_empty] at hq; exact Finset.notMem_empty q hq)
  · have hE_ne : E_set.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE_empty
    have hE_card1 : E_set.card = 1 := by
      have hpos := Finset.Nonempty.card_pos hE_ne
      omega
    obtain ⟨E₀, hE₀_eq⟩ := Finset.card_eq_one.mp hE_card1
    have hE₀_mem : E₀ ∈ E_set := hE₀_eq ▸ Finset.mem_singleton_self E₀
    by_cases hc0 : pf'.refutation.coeff E₀ = 0
    · refine ns_of_coeff_zero fun q hq ↦ ?_
      rw [hE₀_eq, Finset.mem_singleton] at hq
      rw [hq, hc0, zero_mul]
    · obtain ⟨U, hU_mem, hU_poly⟩ := List.mem_map.mp (List.mem_toFinset.mp hE₀_mem)
      let u₀ : Fin pf'.accuracy := ⟨0, pf'.one_le_accuracy⟩
      have hE₀_form : E₀ = U.g u₀ - MvPolynomial.X (Sum.inr (U.extVar u₀)) := by
        rw [← hU_poly, UnstructuredExtPoly.poly_def]
        exact Finset.prod_eq_single u₀
          (fun u _ hu ↦ False.elim (hu (Fin.ext (by omega))))
          (fun h ↦ False.elim (h (Finset.mem_univ u₀)))
      let r₀ : τ' := U.extVar u₀
      let b0 : τ' → ZMod 2 := fun _ ↦ 0
      let b1 : τ' → ZMod 2 := fun r ↦ if r = r₀ then 1 else 0
      let g₀ : MvPolynomial σ (ZMod 2) := evalRight b0 (U.g u₀)
      have hb0_g : evalRight b0 (U.g u₀) = g₀ := rfl
      have hb1_g : evalRight b1 (U.g u₀) = g₀ := by
        refine evalRight_congr_vars_local fun r hr ↦ ?_
        have hr_ne : r ≠ r₀ := by
          intro heq
          subst heq
          exact U.not_mem_vars u₀ u₀ hr
        simp [b1, b0, hr_ne]
      have hE₀_b0 : evalRight b0 E₀ = g₀ := by
        rw [hE₀_form, map_sub, hb0_g, evalRight_X_inr]
        simp [b0]
      have hE₀_b1 : evalRight b1 E₀ = g₀ - 1 := by
        rw [hE₀_form, map_sub, hb1_g, evalRight_X_inr]
        simp [b1, r₀]
      let v0 : σ ⊕ τ' → ZMod 2 := Sum.elim (fun _ ↦ 0) b0
      let v1 : σ ⊕ τ' → ZMod 2 := Sum.elim (fun _ ↦ 0) b1
      have hv_E0_ne : MvPolynomial.eval v0 E₀ ≠ MvPolynomial.eval v1 E₀ := by
        have hg_eq : MvPolynomial.eval v0 (U.g u₀) = MvPolynomial.eval v1 (U.g u₀) := by
          refine eval_congr_vars_local fun z hz ↦ ?_
          cases z with
          | inl _ => rfl
          | inr r =>
            have hne : r ≠ r₀ := fun heq ↦
              U.not_mem_vars u₀ u₀ (by dsimp only [r₀] at heq; rwa [← heq])
            simp [v0, v1, b0, b1, hne]
        intro heq
        rw [hE₀_form, map_sub, map_sub, hg_eq] at heq
        have hdiff : MvPolynomial.eval v0 (MvPolynomial.X (Sum.inr r₀)) =
            MvPolynomial.eval v1 (MvPolynomial.X (Sum.inr r₀)) := by
          linear_combination -heq
        simp [v0, v1, b0, b1, r₀] at hdiff
      have hE₀_nz : E₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hv_E0_ne
        exact hv_E0_ne rfl
      have hE₀_not_F' : E₀ ∉ F' := by
        intro hmem
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hmem
        apply hv_E0_ne
        dsimp only [v0, v1]
        rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
        rfl
      have hE₀_not_R : E₀ ∉ R_ax := by
        intro hmem
        obtain ⟨r, _, rfl⟩ := mem_extFieldAxioms_iff.mp hmem
        apply hv_E0_ne
        rw [fieldAxiom_def, map_sub, map_pow, map_sub, map_pow, MvPolynomial.eval_X,
          MvPolynomial.eval_X]
        have h2a : (v0 (Sum.inr r)) ^ 2 - v0 (Sum.inr r) = 0 := by rw [ZMod.pow_card, sub_self]
        have h2b : (v1 (Sum.inr r)) ^ 2 - v1 (Sum.inr r) = 0 := by rw [ZMod.pow_card, sub_self]
        rw [h2a, h2b]
      let c0E : MvPolynomial σ (ZMod 2) := evalRight b0 (pf'.refutation.coeff E₀)
      let c1E : MvPolynomial σ (ZMod 2) := evalRight b1 (pf'.refutation.coeff E₀)
      let c0F (f : MvPolynomial σ (ZMod 2)) : MvPolynomial σ (ZMod 2) :=
        evalRight b0 (pf'.refutation.coeff (MvPolynomial.rename Sum.inl f))
      let c1F (f : MvPolynomial σ (ZMod 2)) : MvPolynomial σ (ZMod 2) :=
        evalRight b1 (pf'.refutation.coeff (MvPolynomial.rename Sum.inl f))
      have hsum_eval : ∀ b : τ' → ZMod 2,
          (∀ q ∈ R_ax, evalRight (σ := σ) b q = 0) →
          evalRight b (pf'.refutation.coeff E₀) * evalRight b E₀ +
            ∑ f ∈ F,
              evalRight b (pf'.refutation.coeff (MvPolynomial.rename Sum.inl f)) * f = 1 := by
        intro b hkb
        have h1 := congrArg (evalRight (σ := σ) b) pf'.refutation.sum_eq_one
        simp only [map_one, map_sum] at h1
        have hS_eq : F' ∪ E_set ∪ R_ax = insert E₀ (F' ∪ (R_ax \ F')) := by
          rw [hE₀_eq, Finset.union_assoc, Finset.singleton_union, Finset.union_insert,
            Finset.union_sdiff_self_eq_union]
        have hS_mem_eq :
            ∑ q ∈ F' ∪ E_set ∪ R_ax, evalRight b (pf'.refutation.coeff q * q) = 1 := by
          convert h1
        rw [hS_eq, Finset.sum_insert (Finset.notMem_union.mpr
          ⟨hE₀_not_F', fun h ↦ hE₀_not_R (Finset.mem_sdiff.mp h).1⟩),
          Finset.sum_union
            (Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 hx)] at hS_mem_eq
        have hR0 : ∑ q ∈ R_ax \ F', evalRight b (pf'.refutation.coeff q * q) = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by
            rw [map_mul, hkb q (Finset.mem_sdiff.mp hq).1, mul_zero]
        rw [hR0, add_zero, map_mul] at hS_mem_eq
        have himg : ∑ q ∈ F', evalRight b (pf'.refutation.coeff q * q) =
            ∑ f ∈ F, evalRight b (pf'.refutation.coeff (MvPolynomial.rename Sum.inl f)) * f := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦
            MvPolynomial.rename_injective _ Sum.inl_injective h)]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [map_mul, evalRight_rename_inl]
        rwa [← himg]
      have h0_eq : c0E * g₀ + ∑ f ∈ F, c0F f * f = 1 := by
        simpa [c0E, c0F, hE₀_b0] using hsum_eval b0 (hb0_kill b0)
      have h1_eq : c1E * (g₀ - 1) + ∑ f ∈ F, c1F f * f = 1 := by
        simpa [c1E, c1F, hE₀_b1] using hsum_eval b1 (hb0_kill b1)
      obtain ⟨S_x, cx, hcx_eq, hcx_deg⟩ := bool_sq_sub_self_decomp g₀
      let d_x (x : σ) : MvPolynomial σ (ZMod 2) := (c1E - c0E) * cx x
      let extra (f : MvPolynomial σ (ZMod 2)) : MvPolynomial σ (ZMod 2) :=
        ∑ x ∈ S_x with booleanAxiom x = f, d_x x
      refine ⟨{
        coeff := fun f ↦ (1 - g₀) * c0F f + g₀ * c1F f - extra f
        sum_eq_one := by
          have hcomb : (1 - g₀) * (c0E * g₀ + ∑ f ∈ F, c0F f * f) +
              g₀ * (c1E * (g₀ - 1) + ∑ f ∈ F, c1F f * f) = 1 := by
            rw [h0_eq, h1_eq]; ring
          have hextra_sum : ∑ f ∈ F, extra f * f = (c1E - c0E) * (g₀ ^ 2 - g₀) := by
            simp_rw [extra, Finset.sum_mul]
            have hcongr : ∀ f ∈ F,
                (∑ x ∈ S_x with booleanAxiom x = f, d_x x * f) =
                  ∑ x ∈ S_x with booleanAxiom x = f, d_x x * booleanAxiom x := fun f _ ↦
              Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
            rw [Finset.sum_congr rfl hcongr]
            have hfib := Finset.sum_fiberwise_of_maps_to (s := S_x) (t := F)
              (g := booleanAxiom) (f := fun x ↦ d_x x * booleanAxiom x)
              (fun x _ ↦ hbool x)
            rw [hfib]
            simp_rw [d_x, mul_assoc, ← Finset.mul_sum, ← hcx_eq]
          have hF_sum : ∑ f ∈ F, ((1 - g₀) * c0F f + g₀ * c1F f - extra f) * f =
              (1 - g₀) * ∑ f ∈ F, c0F f * f + g₀ * ∑ f ∈ F, c1F f * f -
                (c1E - c0E) * (g₀ ^ 2 - g₀) := by
            rw [← hextra_sum]
            have hterm : ∑ f ∈ F, ((1 - g₀) * c0F f + g₀ * c1F f - extra f) * f =
                ∑ f ∈ F, ((1 - g₀) * (c0F f * f) + g₀ * (c1F f * f) - extra f * f) :=
              Finset.sum_congr rfl fun f _ ↦ by ring
            rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
          have h2 : (2 : MvPolynomial σ (ZMod 2)) = 0 := by
            rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial σ (ZMod 2)) 2]
            have hz : (2 : ZMod 2) = 0 := by decide
            rw [hz, map_zero]
          have hcalc : (1 - g₀) * ∑ f ∈ F, c0F f * f + g₀ * ∑ f ∈ F, c1F f * f -
              (c1E - c0E) * (g₀ ^ 2 - g₀) =
              ((1 - g₀) * (c0E * g₀ + ∑ f ∈ F, c0F f * f) +
                g₀ * (c1E * (g₀ - 1) + ∑ f ∈ F, c1F f * f)) +
              2 * (g₀ * c1E - g₀ * c0E - g₀ ^ 2 * c1E + g₀ ^ 2 * c0E) := by ring
          rw [hF_sum, hcalc, hcomb, h2, zero_mul, add_zero]
      }, ?_⟩
      have hcE_deg : (pf'.refutation.coeff E₀).totalDegree + E₀.totalDegree ≤ D := by
        have hmem : E₀ ∈ F' ∪ E_set ∪ R_ax :=
          Finset.mem_union_left _ (Finset.mem_union_right _ hE₀_mem)
        have hmul : (pf'.refutation.coeff E₀ * E₀).totalDegree ≤ D :=
          pf'.refutation.totalDegree_coeff_mul_le (by convert hmem)
        rwa [MvPolynomial.totalDegree_mul_of_isDomain hc0 hE₀_nz] at hmul
      have hg₀_deg : g₀.totalDegree ≤ E₀.totalDegree := by
        rw [← hE₀_b0]
        exact totalDegree_evalRight_le b0 E₀
      have h1g₀_deg : (1 - g₀).totalDegree ≤ E₀.totalDegree :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hg₀_deg)
      have hc01_deg : (c1E - c0E).totalDegree ≤ (pf'.refutation.coeff E₀).totalDegree :=
        (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (totalDegree_evalRight_le b1 _) (totalDegree_evalRight_le b0 _))
      rw [NSRefutation.degree_le_iff]
      intro f hf
      have hc0f_deg : (c0F f * f).totalDegree ≤ D := by
        have heq : c0F f * f = evalRight b0 (pf'.refutation.coeff (MvPolynomial.rename Sum.inl f) *
            MvPolynomial.rename Sum.inl f) := by
          rw [map_mul, evalRight_rename_inl]
        rw [heq]
        have hmem : MvPolynomial.rename Sum.inl f ∈ F' ∪ E_set ∪ R_ax :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))
        exact (totalDegree_evalRight_le b0 _).trans
          (pf'.refutation.totalDegree_coeff_mul_le (by convert hmem))
      have hc1f_deg : (c1F f * f).totalDegree ≤ D := by
        have heq : c1F f * f = evalRight b1 (pf'.refutation.coeff (MvPolynomial.rename Sum.inl f) *
            MvPolynomial.rename Sum.inl f) := by
          rw [map_mul, evalRight_rename_inl]
        rw [heq]
        have hmem : MvPolynomial.rename Sum.inl f ∈ F' ∪ E_set ∪ R_ax :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))
        exact (totalDegree_evalRight_le b1 _).trans
          (pf'.refutation.totalDegree_coeff_mul_le (by convert hmem))
      have hsub_deg :
          (((1 - g₀) * c0F f + g₀ * c1F f - extra f) * f).totalDegree ≤ 2 * D := by
        rw [sub_mul, add_mul]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · rw [mul_assoc]
            exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
          · rw [mul_assoc]
            exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
        · simp only [extra, Finset.sum_mul]
          refine MvPolynomial.totalDegree_finsetSum_le fun x hx ↦ ?_
          have hxf := (Finset.mem_filter.mp hx).2
          rw [← hxf]
          dsimp only [d_x]
          rw [mul_assoc]
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hcx_le := (hcx_deg x (Finset.mem_filter.mp hx).1).trans
            (Nat.mul_le_mul_left 2 hg₀_deg)
          omega
      exact hsub_deg

end UensAccuracyOneToNS

section BinaryTreeImplicationSystem

/-- Nodes of a complete binary tree of height `H`, indexed by depth `d : Fin (H + 1)` and
level index `j : Fin (2 ^ d)`. -/
@[nolint defsWithUnderscore]
abbrev BinNode (H : ℕ) : Type := Σ d : Fin (H + 1), Fin (2 ^ d.1)

/-- Root node `(0, 0)` of the complete binary tree of height `H`. -/
@[expose, nolint defsWithUnderscore] def rootNode (H : ℕ) : BinNode H :=
  ⟨⟨0, Nat.zero_lt_succ H⟩, ⟨0, by simp⟩⟩

/-- Definitional expansion of `rootNode`. -/
lemma rootNode_def (H : ℕ) :
    rootNode H = ⟨⟨0, Nat.zero_lt_succ H⟩, ⟨0, by simp⟩⟩ := rfl

/-- Left child of an internal node `u` (`u.1.1 < H`). -/
@[expose, nolint defsWithUnderscore]
def leftChild {H : ℕ} (u : BinNode H) (hu : u.1.1 < H) : BinNode H :=
  ⟨⟨u.1.1 + 1, Nat.succ_lt_succ hu⟩, ⟨2 * u.2.1, by rw [pow_succ']; have := u.2.isLt; omega⟩⟩

/-- Definitional expansion of `leftChild`. -/
lemma leftChild_def {H : ℕ} (u : BinNode H) (hu : u.1.1 < H) :
    leftChild u hu =
      ⟨⟨u.1.1 + 1, Nat.succ_lt_succ hu⟩,
        ⟨2 * u.2.1, by rw [pow_succ']; have := u.2.isLt; omega⟩⟩ := rfl

/-- Right child of an internal node `u` (`u.1.1 < H`). -/
@[expose, nolint defsWithUnderscore]
def rightChild {H : ℕ} (u : BinNode H) (hu : u.1.1 < H) : BinNode H :=
  ⟨⟨u.1.1 + 1, Nat.succ_lt_succ hu⟩, ⟨2 * u.2.1 + 1, by rw [pow_succ']; have := u.2.isLt; omega⟩⟩

/-- Definitional expansion of `rightChild`. -/
lemma rightChild_def {H : ℕ} (u : BinNode H) (hu : u.1.1 < H) :
    rightChild u hu =
      ⟨⟨u.1.1 + 1, Nat.succ_lt_succ hu⟩,
        ⟨2 * u.2.1 + 1, by rw [pow_succ']; have := u.2.isLt; omega⟩⟩ := rfl

/-- Implication polynomial at node `u`: `1 - x_u` at leaves (`u.1.1 = H`) and
`x_{left u} x_{right u} (1 - x_u)` at internal nodes (`u.1.1 < H`). -/
@[expose, nolint defsWithUnderscore] noncomputable def nodeAxiom {H : ℕ} (u : BinNode H) :
    MvPolynomial (BinNode H) (ZMod 2) :=
  if hu : u.1.1 < H then
    MvPolynomial.X (leftChild u hu) * MvPolynomial.X (rightChild u hu) * (1 - MvPolynomial.X u)
  else
    1 - MvPolynomial.X u

/-- Definitional expansion of `nodeAxiom`. -/
lemma nodeAxiom_def {H : ℕ} (u : BinNode H) :
    nodeAxiom u =
      if hu : u.1.1 < H then
        MvPolynomial.X (leftChild u hu) * MvPolynomial.X (rightChild u hu) * (1 - MvPolynomial.X u)
      else
        1 - MvPolynomial.X u := rfl

/-- Complete binary-tree implication polynomial system over $\mathbb{F}_2$ of height `H`,
combining `x_{root} = 0`, all Boolean axioms `x_u^2 - x_u`, and `nodeAxiom u` for all nodes. -/
@[nolint defsWithUnderscore]
noncomputable def binF (H : ℕ) : Finset (MvPolynomial (BinNode H) (ZMod 2)) :=
  {MvPolynomial.X (rootNode H)} ∪
    (Finset.univ.image booleanAxiom) ∪
    (Finset.univ.image nodeAxiom)

/-- The root negation variable $x_{\mathrm{root}}$ belongs to `binF H`. -/
lemma mem_binF_root (H : ℕ) : MvPolynomial.X (rootNode H) ∈ binF H :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))

/-- Every Boolean axiom $x_u^2 - x_u$ belongs to `binF H`. -/
lemma mem_binF_booleanAxiom (H : ℕ) (u : BinNode H) : booleanAxiom u ∈ binF H :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))

/-- Every node implication axiom `nodeAxiom u` belongs to `binF H`. -/
lemma mem_binF_nodeAxiom {H : ℕ} (u : BinNode H) : nodeAxiom u ∈ binF H :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))

/-- Every variable in `binF H` has its Boolean axiom in `binF H`. -/
theorem binF_hasBooleanAxioms (H : ℕ) : HasBooleanAxioms (binF H) := fun u ↦
  mem_binF_booleanAxiom H u

/-- Every `nodeAxiom u` is a nonzero polynomial. -/
theorem nodeAxiom_ne_zero {H : ℕ} (u : BinNode H) : nodeAxiom u ≠ 0 := by
  by_cases hu : u.1.1 < H
  · simp only [nodeAxiom, dite_eq_left hu]
    intro h0
    let a : BinNode H → ZMod 2 := fun v ↦
      if v = leftChild u hu ∨ v = rightChild u hu then 1 else 0
    have hv := congrArg (MvPolynomial.eval a) h0
    have hl : leftChild u hu ≠ u := fun h ↦ by
      have := congrArg (fun z : BinNode H ↦ z.1.1) h
      simp [leftChild] at this
    have hr : rightChild u hu ≠ u := fun h ↦ by
      have := congrArg (fun z : BinNode H ↦ z.1.1) h
      simp [rightChild] at this
    simp [a, hl.symm, hr.symm] at hv
  · simp only [nodeAxiom, dite_eq_right hu]
    intro h0
    have hv := congrArg (MvPolynomial.eval fun _ ↦ (0 : ZMod 2)) h0
    simp at hv

/-- A leaf `nodeAxiom u` has total degree `1`. -/
theorem nodeAxiom_totalDegree_leaf {H : ℕ} {u : BinNode H} (hu : ¬ u.1.1 < H) :
    (nodeAxiom u).totalDegree = 1 := by
  simp only [nodeAxiom, dite_eq_right hu]
  have hle : (1 - MvPolynomial.X u : MvPolynomial (BinNode H) (ZMod 2)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  have hge : 1 ≤ (1 - MvPolynomial.X u : MvPolynomial (BinNode H) (ZMod 2)).totalDegree := by
    have h0ne : (0 : BinNode H →₀ ℕ) ≠ Finsupp.single u 1 :=
      Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
    have hcoeff : (1 - MvPolynomial.X u : MvPolynomial (BinNode H) (ZMod 2)).coeff
        (Finsupp.single u 1) = 1 := by
      simp [MvPolynomial.coeff_one, MvPolynomial.coeff_X, h0ne]
    have hsupp : Finsupp.single u 1 ∈
        (1 - MvPolynomial.X u : MvPolynomial (BinNode H) (ZMod 2)).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    simpa using MvPolynomial.le_totalDegree hsupp
  omega

/-- An internal `nodeAxiom u` has total degree `3`. -/
theorem nodeAxiom_totalDegree_internal {H : ℕ} {u : BinNode H} (hu : u.1.1 < H) :
    (nodeAxiom u).totalDegree = 3 := by
  simp only [nodeAxiom, dite_eq_left hu]
  have hsub_ne : (1 - MvPolynomial.X u : MvPolynomial (BinNode H) (ZMod 2)) ≠ 0 := by
    intro h0
    have hv := congrArg (MvPolynomial.eval fun _ ↦ (0 : ZMod 2)) h0
    simp at hv
  rw [MvPolynomial.totalDegree_mul_of_isDomain
    (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) hsub_ne,
    MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _),
    MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  have h1deg : (1 - MvPolynomial.X u : MvPolynomial (BinNode H) (ZMod 2)).totalDegree = 1 := by
    have hle : (1 - MvPolynomial.X u : MvPolynomial (BinNode H) (ZMod 2)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
    have hge : 1 ≤ (1 - MvPolynomial.X u : MvPolynomial (BinNode H) (ZMod 2)).totalDegree := by
      have h0ne : (0 : BinNode H →₀ ℕ) ≠ Finsupp.single u 1 :=
        Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      have hcoeff : (1 - MvPolynomial.X u : MvPolynomial (BinNode H) (ZMod 2)).coeff
          (Finsupp.single u 1) = 1 := by
        simp [MvPolynomial.coeff_one, MvPolynomial.coeff_X, h0ne]
      have hsupp : Finsupp.single u 1 ∈
          (1 - MvPolynomial.X u : MvPolynomial (BinNode H) (ZMod 2)).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
      simpa using MvPolynomial.le_totalDegree hsupp
    omega
  rw [h1deg]

end BinaryTreeImplicationSystem

section PatersonHewittDesign

private inductive ReachableFromEmpty (H D : ℕ) : Finset (BinNode H) → Prop
  | empty : ReachableFromEmpty H D ∅
  | leaf_insert {S : Finset (BinNode H)} {u : BinNode H} :
      u.1.1 = H → (insert u S).card ≤ D → ReachableFromEmpty H D S →
      ReachableFromEmpty H D (insert u S)
  | leaf_erase {S : Finset (BinNode H)} {u : BinNode H} :
      u.1.1 = H → ReachableFromEmpty H D (insert u S) →
      ReachableFromEmpty H D S
  | node_insert {S : Finset (BinNode H)} {u : BinNode H} (hu : u.1.1 < H) :
      leftChild u hu ∈ S → rightChild u hu ∈ S → (insert u S).card ≤ D →
      ReachableFromEmpty H D S → ReachableFromEmpty H D (insert u S)
  | node_erase {S : Finset (BinNode H)} {u : BinNode H} (hu : u.1.1 < H) :
      leftChild u hu ∈ S → rightChild u hu ∈ S →
      ReachableFromEmpty H D (insert u S) → ReachableFromEmpty H D S

private def inSubtree {H : ℕ} (u v : BinNode H) : Bool :=
  decide (u.1.1 ≤ v.1.1 ∧ v.2.1 / 2 ^ (v.1.1 - u.1.1) = u.2.1)

private lemma inSubtree_self {H : ℕ} (u : BinNode H) : inSubtree u u = true := by
  simp [inSubtree]

private lemma inSubtree_of_leftChild {H : ℕ} {u v : BinNode H} (hu : u.1.1 < H)
    (hv : inSubtree (leftChild u hu) v = true) : inSubtree u v = true := by
  dsimp only [inSubtree, leftChild] at hv ⊢
  rw [decide_eq_true_iff] at hv ⊢
  obtain ⟨hle, hdiv⟩ := hv
  refine ⟨by omega, ?_⟩
  have hk : v.1.1 - u.1.1 = (v.1.1 - (u.1.1 + 1)) + 1 := by omega
  rw [hk, pow_succ, ← Nat.div_div_eq_div_mul, hdiv, Nat.mul_div_right _ (by decide)]

private lemma inSubtree_of_rightChild {H : ℕ} {u v : BinNode H} (hu : u.1.1 < H)
    (hv : inSubtree (rightChild u hu) v = true) : inSubtree u v = true := by
  dsimp only [inSubtree, rightChild] at hv ⊢
  rw [decide_eq_true_iff] at hv ⊢
  obtain ⟨hle, hdiv⟩ := hv
  refine ⟨by omega, ?_⟩
  have hk : v.1.1 - u.1.1 = (v.1.1 - (u.1.1 + 1)) + 1 := by omega
  rw [hk, pow_succ, ← Nat.div_div_eq_div_mul, hdiv]
  omega

private lemma inSubtree_left_right_disjoint {H : ℕ} (u : BinNode H) (hu : u.1.1 < H)
    {v : BinNode H} (hl : inSubtree (leftChild u hu) v = true)
    (hr : inSubtree (rightChild u hu) v = true) : False := by
  dsimp only [inSubtree, leftChild, rightChild] at hl hr
  rw [decide_eq_true_iff] at hl hr
  have hcontra := hl.2.symm.trans hr.2
  omega

private def blocked {H : ℕ} (S : Finset (BinNode H)) (d : ℕ) :
    ∀ u : BinNode H, H - u.1.1 ≤ d → Bool
  | u, hd =>
    if hu : u.1.1 < H then
      u ∈ S ||
        (blocked S (d - 1) (leftChild u hu) (by dsimp only [leftChild]; omega) &&
          blocked S (d - 1) (rightChild u hu) (by dsimp only [rightChild]; omega))
    else
      u ∈ S
termination_by d

private lemma blocked_pos {H : ℕ} (S : Finset (BinNode H)) (d : ℕ) (u : BinNode H)
    (hd : H - u.1.1 ≤ d) (hu : u.1.1 < H) :
    blocked S d u hd = (decide (u ∈ S) ||
      (blocked S (d - 1) (leftChild u hu) (by dsimp only [leftChild]; omega) &&
        blocked S (d - 1) (rightChild u hu) (by dsimp only [rightChild]; omega))) := by
  conv_lhs => rw [blocked]
  exact dite_eq_left hu

private lemma blocked_neg {H : ℕ} (S : Finset (BinNode H)) (d : ℕ) (u : BinNode H)
    (hd : H - u.1.1 ≤ d) (hu : ¬ u.1.1 < H) :
    blocked S d u hd = decide (u ∈ S) := by
  conv_lhs => rw [blocked]
  exact dite_eq_right hu

private lemma blocked_eq_of_depth {H : ℕ} (S : Finset (BinNode H)) :
    ∀ d₁ d₂ u h₁ h₂, blocked S d₁ u h₁ = blocked S d₂ u h₂
  | 0, d₂, u, h₁, h₂ => by
    have hu : ¬ u.1.1 < H := by omega
    rw [blocked_neg S 0 u h₁ hu, blocked_neg S d₂ u h₂ hu]
  | d₁ + 1, 0, u, h₁, h₂ => by
    have hu : ¬ u.1.1 < H := by omega
    rw [blocked_neg S (d₁ + 1) u h₁ hu, blocked_neg S 0 u h₂ hu]
  | d₁ + 1, d₂ + 1, u, h₁, h₂ => by
    by_cases hu : u.1.1 < H
    · rw [blocked_pos S (d₁ + 1) u h₁ hu, blocked_pos S (d₂ + 1) u h₂ hu]
      congr 2
      · exact blocked_eq_of_depth S d₁ d₂ (leftChild u hu) _ _
      · exact blocked_eq_of_depth S d₁ d₂ (rightChild u hu) _ _
    · rw [blocked_neg S (d₁ + 1) u h₁ hu, blocked_neg S (d₂ + 1) u h₂ hu]

private def isBlocked {H : ℕ} (S : Finset (BinNode H)) (u : BinNode H) : Bool :=
  blocked S H u (Nat.sub_le H u.1.1)

private lemma isBlocked_leaf {H : ℕ} (S : Finset (BinNode H)) {u : BinNode H}
    (hu : ¬ u.1.1 < H) :
    isBlocked S u = decide (u ∈ S) :=
  blocked_neg S H u (Nat.sub_le H u.1.1) hu

private lemma isBlocked_internal {H : ℕ} (S : Finset (BinNode H)) {u : BinNode H}
    (hu : u.1.1 < H) :
    isBlocked S u = (decide (u ∈ S) ||
      (isBlocked S (leftChild u hu) && isBlocked S (rightChild u hu))) := by
  dsimp only [isBlocked]
  rw [blocked_pos S H u (Nat.sub_le H u.1.1) hu]
  congr 1
  congr 1
  · exact blocked_eq_of_depth S _ H (leftChild u hu) _ _
  · exact blocked_eq_of_depth S _ H (rightChild u hu) _ _

private lemma isBlocked_of_mem {H : ℕ} (S : Finset (BinNode H)) {u : BinNode H} (hu : u ∈ S) :
    isBlocked S u = true := by
  by_cases hlt : u.1.1 < H
  · rw [isBlocked_internal S hlt, decide_eq_true hu, Bool.true_or]
  · rw [isBlocked_leaf S hlt, decide_eq_true hu]

private lemma isBlocked_mono {H : ℕ} {S₁ S₂ : Finset (BinNode H)} (hsub : S₁ ⊆ S₂) :
    ∀ k (u : BinNode H), H - u.1.1 = k → isBlocked S₁ u = true → isBlocked S₂ u = true := by
  intro k
  induction k with
  | zero =>
    intro u hk hb
    have hu : ¬ u.1.1 < H := by omega
    rw [isBlocked_leaf _ hu, decide_eq_true_eq] at hb ⊢
    exact hsub hb
  | succ k ih =>
    intro u hk hb
    have hu : u.1.1 < H := by have := u.1.isLt; omega
    rw [isBlocked_internal _ hu] at hb ⊢
    rcases Bool.or_eq_true_iff.mp hb with hum | hlr
    · rw [Bool.or_eq_true_iff]; left
      exact decide_eq_true (hsub (of_decide_eq_true hum))
    · rw [Bool.or_eq_true_iff]; right
      rcases Bool.and_eq_true_iff.mp hlr with ⟨hl, hr⟩
      exact Bool.and_eq_true_iff.mpr
        ⟨ih (leftChild u hu) (by dsimp only [leftChild]; omega) hl,
         ih (rightChild u hu) (by dsimp only [rightChild]; omega) hr⟩

private lemma isBlocked_insert_internal_eq {H : ℕ} {S : Finset (BinNode H)} {w : BinNode H}
    (hw : w.1.1 < H) (hlw : leftChild w hw ∈ S) (hrw : rightChild w hw ∈ S) :
    ∀ k (u : BinNode H), H - u.1.1 = k → isBlocked (insert w S) u = isBlocked S u := by
  intro k
  induction k with
  | zero =>
    intro u hk
    have hu : ¬ u.1.1 < H := by omega
    have hne : u ≠ w := fun heq ↦ by rw [heq] at hu; exact hu hw
    rw [isBlocked_leaf _ hu, isBlocked_leaf _ hu]
    exact decide_eq_decide.mpr (Finset.mem_insert.trans (or_iff_right hne))
  | succ k ih =>
    intro u hk
    have hu : u.1.1 < H := by have := u.1.isLt; omega
    rw [isBlocked_internal (insert w S) hu, isBlocked_internal S hu]
    by_cases huw : u = w
    · subst huw
      have hbl : isBlocked S (leftChild u hw) = true := isBlocked_of_mem S hlw
      have hbr : isBlocked S (rightChild u hw) = true := isBlocked_of_mem S hrw
      have hbl' : isBlocked (insert u S) (leftChild u hw) = true :=
        isBlocked_of_mem _ (Finset.mem_insert_of_mem hlw)
      have hbr' : isBlocked (insert u S) (rightChild u hw) = true :=
        isBlocked_of_mem _ (Finset.mem_insert_of_mem hrw)
      simp [hbl, hbr, hbl', hbr']
    · have hmem : decide (u ∈ insert w S) = decide (u ∈ S) :=
        decide_eq_decide.mpr (Finset.mem_insert.trans (or_iff_right huw))
      rw [ih (leftChild u hu) (by dsimp only [leftChild]; omega),
        ih (rightChild u hu) (by dsimp only [rightChild]; omega), hmem]

private lemma card_filter_inSubtree_pos_of_isBlocked {H : ℕ} (T : Finset (BinNode H)) :
    ∀ k (u : BinNode H), H - u.1.1 = k → isBlocked T u = true →
      1 ≤ (T.filter fun v ↦ inSubtree u v).card := by
  intro k
  induction k with
  | zero =>
    intro u hk hb
    have hu : ¬ u.1.1 < H := by omega
    rw [isBlocked_leaf T hu, decide_eq_true_eq] at hb
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hb, inSubtree_self u⟩⟩
  | succ k ih =>
    intro u hk hb
    have hu : u.1.1 < H := by have := u.1.isLt; omega
    rw [isBlocked_internal T hu] at hb
    rcases Bool.or_eq_true_iff.mp hb with hum | hlr
    · exact Finset.card_pos.mpr
        ⟨u, Finset.mem_filter.mpr ⟨of_decide_eq_true hum, inSubtree_self u⟩⟩
    · have hl := ih (leftChild u hu) (by dsimp only [leftChild]; omega)
        (Bool.and_eq_true_iff.mp hlr).1
      refine le_trans hl (Finset.card_le_card fun v hv ↦ ?_)
      obtain ⟨hvT, hvin⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvT, inSubtree_of_leftChild hu hvin⟩

private lemma card_filter_inSubtree_leaf_step {H : ℕ} (S : Finset (BinNode H)) {l : BinNode H}
    (hl : l.1.1 = H) :
    ∀ k (u : BinNode H), H - u.1.1 = k →
      isBlocked (insert l S) u = true → isBlocked S u = false →
      H - u.1.1 + 1 ≤ ((insert l S).filter fun v ↦ inSubtree u v).card := by
  intro k
  induction k with
  | zero =>
    intro u hk hb hnb
    have hu : ¬ u.1.1 < H := by omega
    rw [isBlocked_leaf _ hu, decide_eq_true_eq] at hb
    rw [isBlocked_leaf _ hu, decide_eq_false_iff_not] at hnb
    have hul : u = l := (Finset.mem_insert.mp hb).resolve_right hnb
    subst hul
    have hmem : u ∈ (insert u S).filter fun v ↦ inSubtree u v :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, inSubtree_self u⟩
    have hpos := Finset.card_pos.mpr ⟨u, hmem⟩
    omega
  | succ k ih =>
    intro u hk hb hnb
    have hu : u.1.1 < H := by have := u.1.isLt; omega
    have hul : u ≠ l := fun heq ↦ by rw [heq, hl] at hu; omega
    rw [isBlocked_internal (insert l S) hu] at hb
    rw [isBlocked_internal S hu] at hnb
    have huS : u ∉ S := fun h ↦ by
      have : isBlocked S u = true := isBlocked_of_mem S h
      rw [isBlocked_internal S hu] at this
      simp_all
    have huIS : u ∉ insert l S := fun h ↦ huS ((Finset.mem_insert.mp h).resolve_left hul)
    have hlr_true : isBlocked (insert l S) (leftChild u hu) = true ∧
        isBlocked (insert l S) (rightChild u hu) = true := by
      rw [decide_eq_false_iff_not.mpr huIS, Bool.false_or, Bool.and_eq_true] at hb
      exact hb
    have hlr_false : isBlocked S (leftChild u hu) = false ∨
        isBlocked S (rightChild u hu) = false := by
      rw [decide_eq_false_iff_not.mpr huS, Bool.false_or, Bool.and_eq_false_iff] at hnb
      exact hnb
    let Lf := (insert l S).filter fun v ↦ inSubtree (leftChild u hu) v
    let Rf := (insert l S).filter fun v ↦ inSubtree (rightChild u hu) v
    have hdisj : Disjoint Lf Rf := by
      rw [Finset.disjoint_left]
      intro v hvl hvr
      exact inSubtree_left_right_disjoint u hu
        (Finset.mem_filter.mp hvl).2 (Finset.mem_filter.mp hvr).2
    have hunion : Lf ∪ Rf ⊆ (insert l S).filter fun v ↦ inSubtree u v := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvl | hvr
      · obtain ⟨hvT, hvin⟩ := Finset.mem_filter.mp hvl
        exact Finset.mem_filter.mpr ⟨hvT, inSubtree_of_leftChild hu hvin⟩
      · obtain ⟨hvT, hvin⟩ := Finset.mem_filter.mp hvr
        exact Finset.mem_filter.mpr ⟨hvT, inSubtree_of_rightChild hu hvin⟩
    have hsum_le : Lf.card + Rf.card ≤ ((insert l S).filter fun v ↦ inSubtree u v).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion
    have hdiff : H - (u.1.1 + 1) + 1 = H - u.1.1 := by omega
    dsimp only [Lf, Rf] at hsum_le
    rcases hlr_false with hfl | hfr
    · have hl_rec := ih (leftChild u hu) (by dsimp only [leftChild]; omega) hlr_true.1 hfl
      have hr_pos := card_filter_inSubtree_pos_of_isBlocked (insert l S) k (rightChild u hu)
        (by dsimp only [rightChild]; omega) hlr_true.2
      have hhl : H - (leftChild u hu).1.1 + 1 = H - u.1.1 := by
        change H - (u.1.1 + 1) + 1 = H - u.1.1; exact hdiff
      rw [hhl] at hl_rec
      omega
    · have hr_rec := ih (rightChild u hu) (by dsimp only [rightChild]; omega) hlr_true.2 hfr
      have hl_pos := card_filter_inSubtree_pos_of_isBlocked (insert l S) k (leftChild u hu)
        (by dsimp only [leftChild]; omega) hlr_true.1
      have hhr : H - (rightChild u hu).1.1 + 1 = H - u.1.1 := by
        change H - (u.1.1 + 1) + 1 = H - u.1.1; exact hdiff
      rw [hhr] at hr_rec
      omega

private lemma reachableFromEmpty_not_isBlocked_root {H D : ℕ} (hDH : D < H + 1)
    {S : Finset (BinNode H)} (hR : ReachableFromEmpty H D S) :
    isBlocked S (rootNode H) = false := by
  induction hR with
  | empty =>
    have aux : ∀ k (u : BinNode H), H - u.1.1 = k →
        isBlocked (∅ : Finset (BinNode H)) u = false := by
      intro k
      induction k with
      | zero =>
        intro u hk
        have hu : ¬ u.1.1 < H := by omega
        simp [isBlocked_leaf _ hu]
      | succ k ih =>
        intro u hk
        have hu : u.1.1 < H := by have := u.1.isLt; omega
        rw [isBlocked_internal _ hu, ih (leftChild u hu) (by dsimp only [leftChild]; omega)]
        simp
    exact aux H (rootNode H) rfl
  | leaf_insert hl hcard hS ih =>
    rename_i S' u
    by_contra hnot
    have hb : isBlocked (insert u S') (rootNode H) = true := Bool.eq_true_of_not_eq_false hnot
    have hge := card_filter_inSubtree_leaf_step S' hl H (rootNode H) rfl hb ih
    have hroot0 : (rootNode H).1.1 = 0 := rfl
    have hsub_le :
        ((insert u S').filter fun v ↦ inSubtree (rootNode H) v).card ≤ (insert u S').card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  | leaf_erase hl hIS ih =>
    rename_i S' u
    by_contra hnot
    have hb : isBlocked S' (rootNode H) = true := Bool.eq_true_of_not_eq_false hnot
    have hb' := isBlocked_mono (Finset.subset_insert u S') H (rootNode H) rfl hb
    rw [hb'] at ih
    exact Bool.false_ne_true ih.symm
  | node_insert hu hlu hru hcard hS ih =>
    rename_i S' u
    rw [isBlocked_insert_internal_eq hu hlu hru H (rootNode H) rfl]
    exact ih
  | node_erase hu hlu hru hIS ih =>
    rename_i S' u
    rw [← isBlocked_insert_internal_eq hu hlu hru H (rootNode H) rfl]
    exact ih

private lemma reachableFromEmpty_root_not_mem {H D : ℕ} (hDH : D < H + 1)
    {S : Finset (BinNode H)} (hR : ReachableFromEmpty H D S) :
    rootNode H ∉ S := by
  intro hmem
  have hb := isBlocked_of_mem S hmem
  rw [reachableFromEmpty_not_isBlocked_root hDH hR] at hb
  exact Bool.false_ne_true hb

private lemma X_mul_monomial {σ R : Type*} [CommSemiring R] (u : σ) (m : σ →₀ ℕ) (c : R) :
    (MvPolynomial.X u : MvPolynomial σ R) * MvPolynomial.monomial m c =
      MvPolynomial.monomial (m + Finsupp.single u 1) c := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]

/-- Paterson–Hewitt pebbling `Design` of degree `D < H + 1` over $\mathbb{F}_2$ for `binF H`,
sending a monomial to `1` iff its support has size `≤ D` and is reachable from `∅` in the
bounded-space black pebbling equivalence relation (`ReachableFromEmpty`). -/
@[nolint defsWithUnderscore]
noncomputable def patersonHewittDesign (H D : ℕ) (hDH : D < H + 1) :
    Design (ZMod 2) (binF H) D := by
  classical
  let evalSet (S : Finset (BinNode H)) : ZMod 2 :=
    if S.card ≤ D ∧ ReachableFromEmpty H D S then 1 else 0
  let L_poly : MvPolynomial (BinNode H) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f ↦ ∑ m ∈ f.support, f.coeff m * evalSet m.support
      map_add' := fun f g ↦ by
        have hf : ∑ m ∈ f.support, f.coeff m * evalSet m.support =
            ∑ m ∈ (f + g).support ∪ f.support ∪ g.support, f.coeff m * evalSet m.support :=
          Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left)
            fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
        have hg : ∑ m ∈ g.support, g.coeff m * evalSet m.support =
            ∑ m ∈ (f + g).support ∪ f.support ∪ g.support, g.coeff m * evalSet m.support :=
          Finset.sum_subset Finset.subset_union_right
            fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
        have hfg : ∑ m ∈ (f + g).support, (f + g).coeff m * evalSet m.support =
            ∑ m ∈ (f + g).support ∪ f.support ∪ g.support,
              (f + g).coeff m * evalSet m.support :=
          Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)
            fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
        rw [hfg, hf, hg, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        change (f + g).coeff m * evalSet m.support =
          f.coeff m * evalSet m.support + g.coeff m * evalSet m.support
        have hc : (f + g).coeff m = f.coeff m + g.coeff m := by simp
        rw [hc, add_mul]
      map_smul' := fun a f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hsub : (a • f).support ⊆ f.support := MvPolynomial.support_smul
        have h1 : ∑ m ∈ (a • f).support, (a • f).coeff m * evalSet m.support =
            ∑ m ∈ f.support, (a • f).coeff m * evalSet m.support :=
          Finset.sum_subset hsub fun m _ hm ↦ by
            rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc] }
  have hL_monom : ∀ (m : BinNode H →₀ ℕ),
      L_poly (MvPolynomial.monomial m 1) = evalSet m.support := fun m ↦ by
    change ∑ k ∈ (MvPolynomial.monomial m (1 : ZMod 2)).support,
      (MvPolynomial.monomial m (1 : ZMod 2)).coeff k * evalSet k.support = evalSet m.support
    rw [MvPolynomial.support_monomial, ite_eq_right (one_ne_zero : (1 : ZMod 2) ≠ 0),
      Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl, one_mul]
  have hsupport_card : ∀ (m : BinNode H →₀ ℕ), m.support.card ≤ m.sum fun _ e ↦ e := fun m ↦ by
    calc m.support.card = ∑ _x ∈ m.support, 1 := by simp
      _ ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum fun x hx ↦
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
      _ = m.sum fun _ e ↦ e := rfl
  have hsupport_add_single : ∀ (m : BinNode H →₀ ℕ) (u : BinNode H),
      (m + Finsupp.single u 1).support = insert u m.support := fun m u ↦ by
    ext v
    simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finset.mem_insert]
    by_cases hvu : v = u
    · subst hvu; simp [Finsupp.single_eq_same]
    · simp [Finsupp.single_eq_of_ne hvu, hvu]
  have hsupport_add_single2 : ∀ (m : BinNode H →₀ ℕ) (u : BinNode H),
      (m + Finsupp.single u 2).support = insert u m.support := fun m u ↦ by
    ext v
    simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finset.mem_insert]
    by_cases hvu : v = u
    · subst hvu; simp [Finsupp.single_eq_same]
    · simp [Finsupp.single_eq_of_ne hvu, hvu]
  have heval_leaf_eq : ∀ (S : Finset (BinNode H)) (u : BinNode H),
      u.1.1 = H → S.card ≤ D → (insert u S).card ≤ D →
      evalSet (insert u S) = evalSet S := fun S u hu hS hIS ↦ by
    simp only [evalSet, hS, hIS, true_and]
    by_cases hR : ReachableFromEmpty H D S
    · have hR' := ReachableFromEmpty.leaf_insert hu hIS hR
      simp [hR, hR']
    · have hR' : ¬ ReachableFromEmpty H D (insert u S) :=
        fun h ↦ hR (ReachableFromEmpty.leaf_erase hu h)
      simp [hR, hR']
  have heval_node_eq : ∀ (S : Finset (BinNode H)) (u : BinNode H) (hu : u.1.1 < H),
      leftChild u hu ∈ S → rightChild u hu ∈ S → S.card ≤ D → (insert u S).card ≤ D →
      evalSet (insert u S) = evalSet S := fun S u hu hl hr hS hIS ↦ by
    simp only [evalSet, hS, hIS, true_and]
    by_cases hR : ReachableFromEmpty H D S
    · have hR' := ReachableFromEmpty.node_insert hu hl hr hIS hR
      simp [hR, hR']
    · have hR' : ¬ ReachableFromEmpty H D (insert u S) :=
        fun h ↦ hR (ReachableFromEmpty.node_erase hu hl hr h)
      simp [hR, hR']
  refine
    { toLinearMap := L_poly.comp (MvPolynomial.restrictTotalDegree (BinNode H) (ZMod 2) D).subtype
      map_one' := by
        change L_poly 1 = 1
        rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', hL_monom]
        simp [evalSet, Finsupp.support_zero, ReachableFromEmpty.empty]
      map_mul_mem' := ?_ }
  intro f hf g hfg
  change L_poly (f * g) = 0
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hf_ne : f ≠ 0 := by
      rcases Finset.mem_union.mp hf with hfr | hfn
      · rcases Finset.mem_union.mp hfr with hroot | hbool
        · rw [Finset.mem_singleton.mp hroot]; exact MvPolynomial.X_ne_zero _
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hbool
          intro h0
          have hcoeff := congrArg (fun p : MvPolynomial (BinNode H) (ZMod 2) ↦
            p.coeff (Finsupp.single u 1)) h0
          rw [booleanAxiom_def, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hcoeff
          have hne : Finsupp.single u 2 ≠ Finsupp.single u 1 := fun h ↦ by
            have := congrArg (fun f : BinNode H →₀ ℕ ↦ f u) h
            simp at this
          simp [hne] at hcoeff
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hfn
        exact nodeAxiom_ne_zero u
    have hmul_deg : f.totalDegree + g.totalDegree ≤ D := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain hf_ne hg0]
      exact hfg
    conv_lhs => rw [MvPolynomial.as_sum g, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_deg : (m.sum fun _ e ↦ e) ≤ g.totalDegree := MvPolynomial.le_totalDegree hm
    have hm_card : m.support.card ≤ g.totalDegree := (hsupport_card m).trans hm_deg
    have hmon : MvPolynomial.monomial m (g.coeff m) =
        g.coeff m • MvPolynomial.monomial m (1 : ZMod 2) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, mul_smul_comm, map_smul]
    suffices hkill : L_poly (f * MvPolynomial.monomial m 1) = 0 by rw [hkill, smul_zero]
    rcases Finset.mem_union.mp hf with hfr | hfn
    · rcases Finset.mem_union.mp hfr with hroot | hbool
      · rw [Finset.mem_singleton.mp hroot, X_mul_monomial, hL_monom]
        dsimp only [evalSet]
        split_ifs with hcond
        · exfalso
          rw [hsupport_add_single] at hcond
          exact reachableFromEmpty_root_not_mem hDH hcond.2 (Finset.mem_insert_self _ _)
        · rfl
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hbool
        rw [booleanAxiom_def, sub_mul, map_sub]
        have hX2 : (MvPolynomial.X u) ^ 2 * MvPolynomial.monomial m (1 : ZMod 2) =
            MvPolynomial.monomial (m + Finsupp.single u 2) 1 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, add_comm, mul_one]
        have hX1 : (MvPolynomial.X u) * MvPolynomial.monomial m (1 : ZMod 2) =
            MvPolynomial.monomial (m + Finsupp.single u 1) 1 := X_mul_monomial u m 1
        rw [hX2, hX1, hL_monom, hL_monom, hsupport_add_single2, hsupport_add_single, sub_self]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hfn
      by_cases hu : u.1.1 < H
      · have hdeg3 : (nodeAxiom u).totalDegree = 3 := nodeAxiom_totalDegree_internal hu
        have h3D : 3 ≤ D := by omega
        have hle_m : m.support.card ≤ D - 3 := by
          have : (nodeAxiom u).totalDegree + g.totalDegree ≤ D := hmul_deg
          omega
        rw [nodeAxiom, dite_eq_left hu]
        have hcalc : (MvPolynomial.X (leftChild u hu) * MvPolynomial.X (rightChild u hu) *
            (1 - MvPolynomial.X u)) * MvPolynomial.monomial m (1 : ZMod 2) =
            MvPolynomial.monomial (m + Finsupp.single (rightChild u hu) 1 +
              Finsupp.single (leftChild u hu) 1) 1 -
            MvPolynomial.monomial (m + Finsupp.single (rightChild u hu) 1 +
              Finsupp.single (leftChild u hu) 1 + Finsupp.single u 1) 1 := by
          have h1 : (MvPolynomial.X (leftChild u hu) * MvPolynomial.X (rightChild u hu) *
              (1 - MvPolynomial.X u)) * MvPolynomial.monomial m (1 : ZMod 2) =
              MvPolynomial.X (leftChild u hu) * (MvPolynomial.X (rightChild u hu) *
                MvPolynomial.monomial m 1) -
              MvPolynomial.X u * (MvPolynomial.X (leftChild u hu) *
                (MvPolynomial.X (rightChild u hu) * MvPolynomial.monomial m 1)) := by
            ring
          rw [h1, X_mul_monomial, X_mul_monomial, X_mul_monomial]
        rw [hcalc, map_sub, hL_monom, hL_monom]
        simp_rw [hsupport_add_single]
        let S' := insert (leftChild u hu) (insert (rightChild u hu) m.support)
        have hS'_card_lt : S'.card ≤ D - 1 := by
          dsimp only [S']
          have h1 := Finset.card_insert_le (leftChild u hu) (insert (rightChild u hu) m.support)
          have h2 := Finset.card_insert_le (rightChild u hu) m.support
          omega
        have hS'_card : S'.card ≤ D := by omega
        have hIS_card : (insert u S').card ≤ D := by
          have h1 := Finset.card_insert_le u S'
          omega
        have hl_mem : leftChild u hu ∈ S' := Finset.mem_insert_self _ _
        have hr_mem : rightChild u hu ∈ S' :=
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        rw [heval_node_eq S' u hu hl_mem hr_mem hS'_card hIS_card, sub_self]
      · have huH : u.1.1 = H := by have := u.1.isLt; omega
        have hdeg1 : (nodeAxiom u).totalDegree = 1 := nodeAxiom_totalDegree_leaf hu
        have h1D : 1 ≤ D := by omega
        have hle_m : m.support.card ≤ D - 1 := by
          have : (nodeAxiom u).totalDegree + g.totalDegree ≤ D := hmul_deg
          omega
        have hS_card : m.support.card ≤ D := by omega
        have hIS_card : (insert u m.support).card ≤ D := by
          have := Finset.card_insert_le u m.support
          omega
        rw [nodeAxiom, dite_eq_right hu]
        have hcalc : (1 - MvPolynomial.X u) * MvPolynomial.monomial m (1 : ZMod 2) =
            MvPolynomial.monomial m 1 - MvPolynomial.monomial (m + Finsupp.single u 1) 1 := by
          rw [sub_mul, one_mul, X_mul_monomial]
        rw [hcalc, map_sub, hL_monom, hL_monom, hsupport_add_single,
          heval_leaf_eq m.support u huH hS_card hIS_card, sub_self]

end PatersonHewittDesign

end Papers.arxiv_2301_10617
