module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Shan, Dancheng Lu, "Regularity of
   powers of path ideals of line graphs", arXiv:2305.00670, https://arxiv.org/abs/2305.00670,
   DOI: https://doi.org/10.1080/00927872.2024.2367170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2305_00670.Defs
public import Papers.arxiv_2305_00670.GammaAndSplitting

import PaperLib.RingTheory.GradedResolution.RegularSequencePowers
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Base-Case Regularity of `R / I_t(L_n)` and Power-Colon Identity

Formalizes the unconditional base-case regularity formula (Lemma `\ref{3.0}`, `[AF18, Corollary
4.15]`) and the power-colon identity (Lemma `\ref{s-1}`, `[BC23, Lemma 2.1]`) from Section 3 of
Jiawen Shan and Dancheng Lu, *Regularity of powers of path ideals of line graphs*
(`arXiv:2305.00670v1`, `main.tex`; published version DOI
`10.1080/00927872.2024.2367170`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `isHomogeneous_mvPolynomialGrade_pathIdeal`, `isHomogeneous_mvPolynomialGrade_pathIdeal_pow`,
  `map_rename_pathIdeal_pathGraph_shift`: homogeneity of path ideals and powers, and shifted
  subpath embeddings.
* `polyReg_quotient_pathIdeal_pathGraph`, `polyReg_quotient_pathIdeal_pathGraph_of_eq_add`,
  `polyReg_quotient_pathIdeal_pathGraph_eq_zero_of_lt_or_one`: base-case regularity
  `polyReg (K[x_0, ..., x_{n-1}] / I_t(L_n)) = pathIdealGamma n t` (`1 ≤ t`), `(p, d)` piecewise
  evaluation, and vanishing when `n < t ∨ t = 1`.
* `colon_pow_pathIdeal_pathGraph_last`: `(I_t(L_n)^s) : u_{n-t+1} = I_t(L_n)^{s-1}` (`1 ≤ t ≤ n`,
  `1 ≤ s`).
* `witness_pathIdealGamma_and_baseCase_rat`: domain-authentic witness over `ℚ`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2305_00670

/-! ### 1. Homogeneity, shifted subpath embeddings, and base-case regularity -/

section PathGraphBaseCase

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Every path ideal `G.pathIdeal K t` is homogeneous with respect to
`TauCeti.mvPolynomialGrade V K`. -/
theorem isHomogeneous_mvPolynomialGrade_pathIdeal {V : Type*} (K : Type*) [CommRing K]
    (G : SimpleGraph V) (t : ℕ) :
    (G.pathIdeal K t).IsHomogeneous (TauCeti.mvPolynomialGrade V K) :=
  TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K (SimpleGraph.isMonomialIdeal_pathIdeal K G t)

/-- Every power `(G.pathIdeal K t) ^ s` of a path ideal is homogeneous with respect to
`TauCeti.mvPolynomialGrade V K`. -/
theorem isHomogeneous_mvPolynomialGrade_pathIdeal_pow {V : Type*} (K : Type*) [CommRing K]
    (G : SimpleGraph V) (t s : ℕ) :
    ((G.pathIdeal K t) ^ s).IsHomogeneous (TauCeti.mvPolynomialGrade V K) :=
  TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K
    ((SimpleGraph.isMonomialIdeal_pathIdeal K G t).pow s)

/-- Shifted embedding of `(SimpleGraph.pathGraph m).pathIdeal R t` into `MvPolynomial (Fin n) R`
along `j ↦ a + j` (`1 ≤ t ≤ m`, `a + m ≤ n`). -/
theorem map_rename_pathIdeal_pathGraph_shift (R : Type*) [CommSemiring R] {a m n t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ m) (ham : a + m ≤ n) :
    Ideal.map (MvPolynomial.rename
        (fun j : Fin m ↦ (⟨a + j.1, by omega⟩ : Fin n))).toRingHom
        ((SimpleGraph.pathGraph m).pathIdeal R t) =
      Ideal.span (Set.range fun k : Fin (m - t + 1) ↦
        SimpleGraph.pathSegmentMonomial R (by omega : t ≤ n) ⟨a + k.1, by omega⟩) := by
  rw [SimpleGraph.pathIdeal_pathGraph_eq_span R ht1 ht, Ideal.map_span, ← Set.range_comp]
  congr 1; ext p
  simp only [Set.mem_range, Function.comp_apply]
  refine exists_congr fun k ↦ ?_
  have hren : MvPolynomial.rename (fun j : Fin m ↦ (⟨a + j.1, by omega⟩ : Fin n))
      (SimpleGraph.pathSegmentMonomial R ht k) =
      SimpleGraph.pathSegmentMonomial R (by omega : t ≤ n) ⟨a + k.1, by omega⟩ := by
    rw [SimpleGraph.pathSegmentMonomial_def, SimpleGraph.pathSegmentMonomial_def, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.rename_X]
    exact congrArg MvPolynomial.X (Fin.ext (by dsimp; omega))
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hren]

private lemma range_fin_sub_self_add_one {α : Type*} (t : ℕ) (f : Fin (t - t + 1) → α) :
    Set.range f = {f ⟨0, by omega⟩} := by
  ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ hk.symm.trans (congrArg f (Fin.ext (by omega))),
    fun hy ↦ ⟨⟨0, by omega⟩, hy.symm⟩⟩

private lemma span_range_pathSegmentMonomial_eq (R : Type*) [CommSemiring R]
    {n t m : ℕ} (ht : t ≤ n) (hm : m ≤ n - t + 1) :
    Ideal.span (Set.range fun k : Fin m ↦
        SimpleGraph.pathSegmentMonomial R ht ⟨k.1, by omega⟩) =
      Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        Set.range fun k : Fin m ↦ SimpleGraph.pathSegmentExp ht ⟨k.1, by omega⟩) := by
  congr 1; ext p
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and,
    SimpleGraph.pathSegmentMonomial_eq_monomial]

private lemma span_X_eq_span_monomial (V R : Type*) [CommSemiring R] (v : V) :
    Ideal.span {(MvPolynomial.X v : MvPolynomial V R)} =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        {Finsupp.single v 1}) := by
  congr 1; simp [MvPolynomial.X]

private lemma isMonomialIdeal_span_X (V R : Type*) [CommSemiring R] (v : V) :
    MvPolynomial.IsMonomialIdeal (Ideal.span {(MvPolynomial.X v : MvPolynomial V R)}) :=
  span_X_eq_span_monomial V R v ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

private lemma mem_support_monomial_one {V R : Type*} [CommSemiring R] [Nontrivial R]
    (α : V →₀ ℕ) : α ∈ (MvPolynomial.monomial α (1 : R)).support := by
  classical
  rw [MvPolynomial.support_monomial, ite_eq_right (one_ne_zero : (1 : R) ≠ 0)]
  exact Finset.mem_singleton_self _

private lemma pathSegmentMonomial_mem_mvPolynomialGrade (K : Type) [Field K] {n t : ℕ}
    (ht : t ≤ n) (k : Fin (n - t + 1)) :
    SimpleGraph.pathSegmentMonomial K ht k ∈ TauCeti.mvPolynomialGrade (Fin n) K (t : ℤ) := by
  rw [SimpleGraph.pathSegmentMonomial_eq_monomial]
  simpa [SimpleGraph.pathSegmentExp_degree ht k] using
    TauCeti.monomial_mem_mvPolynomialGrade (Fin n) K (SimpleGraph.pathSegmentExp ht k) (1 : K)

private lemma polyReg_quotientIdealObj_eq {V K : Type} [Field K] [Finite V]
    {I J : Ideal (MvPolynomial V K)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V K))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V K)) (h : I = J) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V K I hI) =
      TauCeti.polyReg (TauCeti.quotientIdealObj V K J hJ) :=
  TauCeti.polyReg_of_iso (CategoryTheory.eqToIso (by congr 1))

private lemma polyReg_quotient_pathIdeal_pathGraph_one (K : Type) [Field K] (n : ℕ) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K ((SimpleGraph.pathGraph n).pathIdeal K 1)
        (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph n) 1)) =
      (pathIdealGamma n 1 : WithBot ℤ) := by
  let u : Fin n → MvPolynomial (Fin n) K := MvPolynomial.X
  have hu : ∀ i, u i ∈ TauCeti.mvPolynomialGrade (Fin n) K ((fun _ : Fin n ↦ 1) i) :=
    fun i ↦ TauCeti.X_mem_mvPolynomialGrade_one (Fin n) K i
  have hofFn : List.ofFn u = (List.finRange n).map (MvPolynomial.X (R := K)) := List.ofFn_eq_map
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) K) (List.ofFn u) :=
    hofFn ▸ MvPolynomial.isWeaklyRegular_map_X (List.finRange n) (List.nodup_finRange n)
  have hspan : (SimpleGraph.pathGraph n).pathIdeal K 1 = Ideal.span (Set.range u) :=
    SimpleGraph.pathIdeal_one_eq_idealOfVars K (SimpleGraph.pathGraph n)
  have hIhom := TauCeti.isHomogeneous_span_range_of_mem_mvPolynomialGrade hu
  rw [polyReg_quotientIdealObj_eq _ hIhom hspan,
    TauCeti.polyReg_quotientIdealObj_of_isWeaklyRegular (fun _ ↦ le_rfl) hu hreg hIhom,
    pathIdealGamma_one_right]
  simp

private lemma polyReg_quotientIdealObj_span_X (K : Type) [Field K] {n : ℕ} (v : Fin n)
    (hX : (Ideal.span {(MvPolynomial.X v : MvPolynomial (Fin n) K)}).IsHomogeneous
      (TauCeti.mvPolynomialGrade (Fin n) K)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K
      (Ideal.span {(MvPolynomial.X v : MvPolynomial (Fin n) K)}) hX) = 0 := by
  let g : Fin 1 → Fin n := fun _ ↦ v
  have hg : Function.Injective g := fun a b _ ↦ Subsingleton.elim a b
  have hmap : Ideal.map (MvPolynomial.rename g).toRingHom
      ((SimpleGraph.pathGraph 1).pathIdeal K 1) =
      Ideal.span {(MvPolynomial.X v : MvPolynomial (Fin n) K)} := by
    rw [SimpleGraph.pathIdeal_one_eq_idealOfVars, MvPolynomial.idealOfVars,
      Ideal.map_span, ← Set.range_comp, Set.range_unique]
    simp [g]
  rw [polyReg_quotientIdealObj_eq _
      (TauCeti.isHomogeneous_map_rename g
        (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph 1) 1)) hmap.symm,
    polyReg_quotientIdealObj_rename_of_injective hg ((SimpleGraph.pathGraph 1).pathIdeal K 1)
      (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph 1) 1),
    polyReg_quotient_pathIdeal_pathGraph_one K 1, pathIdealGamma_one_right, WithBot.coe_zero]

private lemma polyReg_map_rename_pathGraph (K : Type) [Field K] {m n t : ℕ}
    (f : Fin m → Fin n) (hf : Function.Injective f)
    (hmap : (Ideal.map (MvPolynomial.rename f).toRingHom
      ((SimpleGraph.pathGraph m).pathIdeal K t)).IsHomogeneous
      (TauCeti.mvPolynomialGrade (Fin n) K))
    (ih : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin m) K
      ((SimpleGraph.pathGraph m).pathIdeal K t)
      (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph m) t)) =
      (pathIdealGamma m t : WithBot ℤ)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K
      (Ideal.map (MvPolynomial.rename f).toRingHom
        ((SimpleGraph.pathGraph m).pathIdeal K t)) hmap) =
      (pathIdealGamma m t : WithBot ℤ) := by
  rw [polyReg_quotientIdealObj_eq _
      (TauCeti.isHomogeneous_map_rename f
        (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph m) t)) rfl,
    polyReg_quotientIdealObj_rename_of_injective hf ((SimpleGraph.pathGraph m).pathIdeal K t)
      (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph m) t), ih]

private lemma polyReg_quotient_pathIdeal_pathGraph_self (K : Type) [Field K] {t : ℕ}
    (ht : 1 ≤ t) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin t) K ((SimpleGraph.pathGraph t).pathIdeal K t)
        (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph t) t)) =
      (pathIdealGamma t t : WithBot ℤ) := by
  let u₀ : MvPolynomial (Fin t) K := SimpleGraph.pathSegmentMonomial K le_rfl ⟨0, by omega⟩
  have hu₀_ne : u₀ ≠ 0 := SimpleGraph.pathSegmentMonomial_ne_zero K le_rfl ⟨0, by omega⟩
  have hspan : (SimpleGraph.pathGraph t).pathIdeal K t = Ideal.span {u₀} := by
    rw [SimpleGraph.pathIdeal_pathGraph_eq_span K ht le_rfl, range_fin_sub_self_add_one]
  have hhom : (Ideal.span {u₀}).IsHomogeneous (TauCeti.mvPolynomialGrade (Fin t) K) :=
    hspan ▸ isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph t) t
  have hbot : Ideal.span {u₀} ≠ ⊥ := fun hb ↦
    hu₀_ne ((Submodule.eq_bot_iff _).mp hb _ (Ideal.mem_span_singleton_self _))
  have htop : Ideal.span {u₀} ≠ ⊤ :=
    hspan ▸ SimpleGraph.pathIdeal_ne_top K (SimpleGraph.pathGraph t) t
  have hadd := TauCeti.polyReg_quotientIdealObj_add_one hhom hbot htop
  rw [TauCeti.polyReg_ofIdealObj_span_singleton
    (pathSegmentMonomial_mem_mvPolynomialGrade K le_rfl ⟨0, by omega⟩) hu₀_ne hhom] at hadd
  rw [polyReg_quotientIdealObj_eq _ hhom hspan, pathIdealGamma_self]
  cases hq : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin t) K (Ideal.span {u₀}) hhom) with
  | bot => rw [hq, WithBot.bot_add] at hadd; exact absurd hadd WithBot.bot_ne_coe
  | coe c =>
      rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at hadd
      exact WithBot.coe_eq_coe.mpr (by omega)

private lemma pathIdeal_prefix_eq_span (K : Type) [Field K] {n t : ℕ} (ht : 1 ≤ t)
    (htn_lt : t < n) :
    let htn : t ≤ n := by omega
    Ideal.map (MvPolynomial.rename
        (fun j : Fin (n - 1) ↦ (⟨0 + j.1, by omega⟩ : Fin n))).toRingHom
        ((SimpleGraph.pathGraph (n - 1)).pathIdeal K t) =
      Ideal.span (Set.range fun k : Fin (n - t) ↦
        SimpleGraph.pathSegmentMonomial K htn ⟨k.1, by omega⟩) := by
  intro htn
  rw [map_rename_pathIdeal_pathGraph_shift K (a := 0) (m := n - 1) (n := n)
    ht (by omega : t ≤ n - 1) (by omega)]
  congr 1; ext p; simp only [Set.mem_range, Nat.zero_add]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩, hk⟩, fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩, hk⟩⟩

private lemma isMonomialIdeal_and_support_prefix_pathGraph (K : Type) [Field K]
    {n t m : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hmn : m ≤ n) :
    let f : Fin m → Fin n := fun j ↦ ⟨0 + j.1, by omega⟩
    let J : Ideal (MvPolynomial (Fin n) K) :=
      Ideal.map (MvPolynomial.rename f).toRingHom ((SimpleGraph.pathGraph m).pathIdeal K t)
    MvPolynomial.IsMonomialIdeal J ∧ monomialIdealSupport J ⊆ {w : Fin n | w.1 < m} := by
  intro f J
  by_cases hmt : t ≤ m
  · have hJ_eq : J = Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        Set.range fun k : Fin (m - t + 1) ↦
          SimpleGraph.pathSegmentExp htn ⟨k.1, by omega⟩) := by
      dsimp only [J, f]
      rw [map_rename_pathIdeal_pathGraph_shift K (a := 0) (m := m) (n := n) ht hmt (by omega)]
      simp only [Nat.zero_add]
      exact span_range_pathSegmentMonomial_eq K htn (by omega)
    refine ⟨hJ_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _, fun w hw ↦ ?_⟩
    have hw' := monomialIdealSupport_span_monomial_subset hJ_eq hw
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop, exists_exists_eq_and,
      Finset.mem_coe, Finsupp.mem_support_iff, SimpleGraph.pathSegmentExp_apply] at hw'
    obtain ⟨k, hk⟩ := hw'
    change w.1 < m
    have hk_lt : k.1 < m - t + 1 := k.2
    by_cases hcond : k.1 ≤ w.1 ∧ w.1 < k.1 + t
    · omega
    · simp [hcond] at hk
  · have hbot : J = ⊥ := by
      dsimp only [J]
      rw [SimpleGraph.pathIdeal_pathGraph_eq_bot_of_lt K (Nat.lt_of_not_ge hmt), Ideal.map_bot]
    rw [hbot, monomialIdealSupport_bot]
    exact ⟨MvPolynomial.isMonomialIdeal_bot, Set.empty_subset _⟩

private lemma colon_prefix_pathIdeal_pathGraph (K : Type) [Field K] {n t : ℕ}
    (ht2 : 2 ≤ t) (htn : t ≤ n) (htn_lt : t < n) :
    (Ideal.span (Set.range fun k : Fin (n - t) ↦
        SimpleGraph.pathSegmentMonomial K htn ⟨k.1, by omega⟩)).colon
      {SimpleGraph.pathSegmentMonomial K htn ⟨n - t, Nat.lt_succ_self _⟩} =
      Ideal.map (MvPolynomial.rename
        (fun j : Fin (n - t - 1) ↦ (⟨0 + j.1, by omega⟩ : Fin n))).toRingHom
        ((SimpleGraph.pathGraph (n - t - 1)).pathIdeal K t) ⊔
      Ideal.span {MvPolynomial.X (⟨n - t - 1, by omega⟩ : Fin n)} := by
  have ht : 1 ≤ t := by omega
  set u := SimpleGraph.pathSegmentMonomial K htn ⟨n - t, Nat.lt_succ_self _⟩
  set I' : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span (Set.range fun k : Fin (n - t) ↦
      SimpleGraph.pathSegmentMonomial K htn ⟨k.1, by omega⟩)
  set v₀ : Fin n := ⟨n - t - 1, by omega⟩
  set J : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.map (MvPolynomial.rename
      (fun j : Fin (n - t - 1) ↦ (⟨0 + j.1, by omega⟩ : Fin n))).toRingHom
      ((SimpleGraph.pathGraph (n - t - 1)).pathIdeal K t)
  have hu_eq : u = MvPolynomial.monomial
      (SimpleGraph.pathSegmentExp htn ⟨n - t, Nat.lt_succ_self _⟩) (1 : K) :=
    SimpleGraph.pathSegmentMonomial_eq_monomial K htn _
  have hI'_exp : I' = Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
      Set.range fun k : Fin (n - t) ↦ SimpleGraph.pathSegmentExp htn ⟨k.1, by omega⟩) :=
    span_range_pathSegmentMonomial_eq K htn (Nat.le_succ _)
  have hI'_mon : MvPolynomial.IsMonomialIdeal I' :=
    hI'_exp ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hC_mon : MvPolynomial.IsMonomialIdeal (I'.colon {u}) :=
    hu_eq ▸ hI'_mon.isMonomialIdeal_colon_singleton_monomial _
  have hJ_mon : MvPolynomial.IsMonomialIdeal J :=
    (isMonomialIdeal_and_support_prefix_pathGraph K ht htn (by omega : n - t - 1 ≤ n)).1
  have hX_mon := isMonomialIdeal_span_X (Fin n) K v₀
  refine (hC_mon.ext_iff (hJ_mon.sup hX_mon)).mpr fun β ↦ ⟨fun hβ ↦ ?_, fun hβ ↦ ?_⟩
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, hu_eq,
      MvPolynomial.monomial_mul_monomial, mul_one, hI'_exp,
      MvPolynomial.mem_ideal_span_monomial_image] at hβ
    obtain ⟨α, ⟨k, rfl⟩, hle⟩ := hβ _ (mem_support_monomial_one _)
    by_cases hk : k.1 + t ≤ n - t - 1
    · apply Ideal.mem_sup_left
      have hgen_mem : MvPolynomial.monomial
          (SimpleGraph.pathSegmentExp htn ⟨k.1, by omega⟩) (1 : K) ∈ J := by
        dsimp only [J]
        rw [map_rename_pathIdeal_pathGraph_shift K (a := 0) (m := n - t - 1) (n := n)
          ht (by omega : t ≤ n - t - 1) (by omega),
          ← SimpleGraph.pathSegmentMonomial_eq_monomial K htn ⟨k.1, by omega⟩]
        exact Ideal.subset_span ⟨⟨k.1, by omega⟩, by simp⟩
      refine MvPolynomial.monomial_one_mem_of_le (fun w ↦ ?_) hgen_mem
      have hw := hle w
      simp only [Finsupp.add_apply, SimpleGraph.pathSegmentExp_apply] at hw ⊢
      split_ifs at hw ⊢ <;> omega
    · apply Ideal.mem_sup_right
      have hv₀ := hle v₀
      simp only [Finsupp.add_apply, SimpleGraph.pathSegmentExp_apply] at hv₀
      split_ifs at hv₀ <;> try (dsimp [v₀] at *; omega)
      exact MvPolynomial.monomial_one_mem_of_le (Finsupp.single_le_iff.mpr (by omega))
        (Ideal.subset_span (Set.mem_singleton _))
  · rw [Submodule.mem_colon_singleton, smul_eq_mul]
    rcases (hJ_mon.monomial_mem_sup_iff hX_mon).mp hβ with hJ_mem | hX_mem
    · refine I'.mul_mem_right u ?_
      dsimp only [J] at hJ_mem
      by_cases hsub_t : t ≤ n - t - 1
      · rw [map_rename_pathIdeal_pathGraph_shift K (a := 0) (m := n - t - 1) (n := n)
          ht hsub_t (by omega)] at hJ_mem
        exact (Ideal.span_le.mpr (by
          rintro _ ⟨k, rfl⟩; exact Ideal.subset_span ⟨⟨k.1, by omega⟩, by simp⟩)) hJ_mem
      · rw [SimpleGraph.pathIdeal_pathGraph_eq_bot_of_lt K (Nat.lt_of_not_ge hsub_t),
          Ideal.map_bot] at hJ_mem
        exact (Submodule.mem_bot _).mp hJ_mem ▸ I'.zero_mem
    · rw [span_X_eq_span_monomial, MvPolynomial.mem_ideal_span_monomial_image] at hX_mem
      obtain ⟨α, rfl, hle⟩ := hX_mem β (mem_support_monomial_one β)
      rw [hu_eq, MvPolynomial.monomial_mul_monomial, mul_one]
      have hmem_prev : MvPolynomial.monomial
          (SimpleGraph.pathSegmentExp htn ⟨n - t - 1, by omega⟩) (1 : K) ∈ I' := by
        rw [← SimpleGraph.pathSegmentMonomial_eq_monomial]
        exact Ideal.subset_span ⟨⟨n - t - 1, by omega⟩, rfl⟩
      refine MvPolynomial.monomial_one_mem_of_le (fun w ↦ ?_) hmem_prev
      have hbv₀ : 1 ≤ β v₀ := Finsupp.single_le_iff.mp hle
      simp only [Finsupp.add_apply, SimpleGraph.pathSegmentExp_apply]
      split_ifs <;>
        first | omega | (have : w = v₀ := Fin.ext (by dsimp [v₀]; omega); subst this; omega)

private lemma polyReg_quotient_pathIdeal_pathGraph_aux (K : Type) [Field K] :
    ∀ (n t : ℕ), 1 ≤ t →
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K ((SimpleGraph.pathGraph n).pathIdeal K t)
          (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph n) t)) =
        (pathIdealGamma n t : WithBot ℤ)
  | n, t, ht => by
    by_cases hnt : n < t
    · rw [polyReg_quotientIdealObj_eq _
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin n) K
            MvPolynomial.isMonomialIdeal_bot) (SimpleGraph.pathIdeal_pathGraph_eq_bot_of_lt K hnt),
        polyReg_quotientIdealObj_bot, pathIdealGamma_of_lt hnt, WithBot.coe_zero]
    · have htn : t ≤ n := Nat.le_of_not_lt hnt
      rcases eq_or_lt_of_le ht with rfl | ht2
      · exact polyReg_quotient_pathIdeal_pathGraph_one K n
      · rcases eq_or_lt_of_le htn with rfl | htn_lt
        · exact polyReg_quotient_pathIdeal_pathGraph_self K ht
        · set u := SimpleGraph.pathSegmentMonomial K htn ⟨n - t, Nat.lt_succ_self _⟩
          have hu_mem := pathSegmentMonomial_mem_mvPolynomialGrade K htn ⟨n - t, Nat.lt_succ_self _⟩
          let fPrev : Fin (n - 1) → Fin n := fun j ↦ ⟨0 + j.1, by omega⟩
          set I' : Ideal (MvPolynomial (Fin n) K) :=
            Ideal.map (MvPolynomial.rename fPrev).toRingHom
              ((SimpleGraph.pathGraph (n - 1)).pathIdeal K t)
          have hI'_hom : I'.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin n) K) :=
            TauCeti.isHomogeneous_map_rename fPrev
              (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph (n - 1)) t)
          have hI'_span : I' = Ideal.span (Set.range fun k : Fin (n - t) ↦
              SimpleGraph.pathSegmentMonomial K htn ⟨k.1, by omega⟩) :=
            pathIdeal_prefix_eq_span K ht htn_lt
          have hI_sup : I' ⊔ Ideal.span {u} = (SimpleGraph.pathGraph n).pathIdeal K t := by
            rw [hI'_span, SimpleGraph.pathIdeal_pathGraph_eq_span K ht htn, ← Ideal.span_union]
            congr 1; ext p
            simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
            refine ⟨?_, ?_⟩
            · rintro (⟨k, rfl⟩ | rfl)
              · exact ⟨⟨k.1, by omega⟩, rfl⟩
              · dsimp only [u]; exact ⟨⟨n - t, Nat.lt_succ_self _⟩, rfl⟩
            · rintro ⟨k, rfl⟩
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hk | hk
              · exact Or.inl ⟨⟨k.1, hk⟩, rfl⟩
              · exact Or.inr (congrArg (SimpleGraph.pathSegmentMonomial K htn) (Fin.ext hk))
          let v₀ : Fin n := ⟨n - t - 1, by omega⟩
          let fJ : Fin (n - t - 1) → Fin n := fun j ↦ ⟨0 + j.1, by omega⟩
          let J : Ideal (MvPolynomial (Fin n) K) :=
            Ideal.map (MvPolynomial.rename fJ).toRingHom
              ((SimpleGraph.pathGraph (n - t - 1)).pathIdeal K t)
          let I_X : Ideal (MvPolynomial (Fin n) K) := Ideal.span {MvPolynomial.X v₀}
          have hcol : I'.colon {u} = J ⊔ I_X :=
            hI'_span ▸ colon_prefix_pathIdeal_pathGraph K ht2 htn htn_lt
          let SC := TauCeti.colonShortComplex hu_mem hI'_hom
          have hSC : SC.ShortExact := TauCeti.colonShortComplex_shortExact hu_mem hI'_hom
          have hX₁_eq : TauCeti.polyReg SC.X₁ =
              ((pathIdealGamma (n - t - 1) t + (t : ℤ) : ℤ) : WithBot ℤ) := by
            have hcol_hom := hI'_hom.colon_singleton ⟨(t : ℤ), hu_mem⟩
            obtain ⟨hJ_mon, hJ_supp⟩ :=
              isMonomialIdeal_and_support_prefix_pathGraph K ht htn (by omega : n - t - 1 ≤ n)
            have hX_mon := isMonomialIdeal_span_X (Fin n) K v₀
            have hdisjJX : Disjoint (monomialIdealSupport J) (monomialIdealSupport I_X) := by
              rw [Set.disjoint_left]
              intro w hwJ hwX
              have h1 : w.1 < n - t - 1 := hJ_supp hwJ
              have h2 : w = v₀ := monomialIdealSupport_span_X_subset v₀ hwX
              subst h2; dsimp [v₀] at h1; omega
            have hC_reg : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K (I'.colon {u})
                hcol_hom) = (pathIdealGamma (n - t - 1) t : WithBot ℤ) := by
              rw [polyReg_quotientIdealObj_eq hcol_hom
                  (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin n) K (hJ_mon.sup hX_mon))
                  hcol,
                polyReg_quotientIdealObj_sup_of_disjoint_monomialIdealSupport
                  hJ_mon hX_mon hdisjJX,
                polyReg_map_rename_pathGraph K fJ
                  (fun a b h ↦ Fin.ext (by simpa [fJ] using congrArg Fin.val h)) _
                  (polyReg_quotient_pathIdeal_pathGraph_aux K (n - t - 1) t ht),
                polyReg_quotientIdealObj_span_X K v₀ _, add_zero]
            have : Module.Finite (MvPolynomial (Fin n) K)
                ((TauCeti.quotientIdealObj (Fin n) K (I'.colon {u}) hcol_hom).shiftObj (t : ℤ)) :=
              inferInstanceAs (Module.Finite (MvPolynomial (Fin n) K)
                (MvPolynomial (Fin n) K ⧸ I'.colon {u}))
            change TauCeti.polyReg ((TauCeti.quotientIdealObj (Fin n) K (I'.colon {u})
              hcol_hom).shiftObj (t : ℤ)) = _
            rw [TauCeti.polyReg_shiftObj, hC_reg, ← WithBot.coe_add]
          have hX₂_eq : TauCeti.polyReg SC.X₂ = (pathIdealGamma (n - 1) t : WithBot ℤ) :=
            polyReg_map_rename_pathGraph K fPrev
              (fun a b h ↦ Fin.ext (by simpa [fPrev] using congrArg Fin.val h)) hI'_hom
              (polyReg_quotient_pathIdeal_pathGraph_aux K (n - 1) t ht)
          let Q := TauCeti.quotientIdealObj (Fin n) K ((SimpleGraph.pathGraph n).pathIdeal K t)
            (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph n) t)
          have hX₃_eq : TauCeti.polyReg SC.X₃ = TauCeti.polyReg Q :=
            polyReg_quotientIdealObj_eq _ _ hI_sup
          have hlt : TauCeti.polyReg SC.X₂ < TauCeti.polyReg SC.X₁ := by
            rw [hX₂_eq, hX₁_eq, WithBot.coe_lt_coe, pathIdealGamma_sub_sub_one_add (by omega)]
            exact Int.lt_add_one_iff.mpr (pathIdealGamma_mono ht (by omega : n - 1 ≤ n))
          have h13 := TauCeti.polyReg_X₁_eq_X₃_add_one_of_lt hSC hlt
          rw [hX₁_eq, pathIdealGamma_sub_sub_one_add (by omega), hX₃_eq] at h13
          change TauCeti.polyReg Q = _
          cases hq : TauCeti.polyReg Q with
          | bot => rw [hq, WithBot.bot_add] at h13; exact absurd h13 WithBot.coe_ne_bot
          | coe c =>
              rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at h13
              exact WithBot.coe_eq_coe.mpr (by omega)
termination_by n _ _ => n

/-- **Base-case regularity of path ideals of line graphs** (Lemma `\ref{3.0}`,
`[AF18, Corollary 4.15]`): for any field `K`, any `n : ℕ`, and `1 ≤ t`,
`polyReg (K[x_0, ..., x_{n-1}] / I_t(L_n)) = Γ(n, t)`. -/
theorem polyReg_quotient_pathIdeal_pathGraph (K : Type) [Field K] {n t : ℕ} (ht : 1 ≤ t) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K ((SimpleGraph.pathGraph n).pathIdeal K t)
        (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph n) t)) =
      (pathIdealGamma n t : WithBot ℤ) :=
  polyReg_quotient_pathIdeal_pathGraph_aux K n t ht

/-- Explicit `(p, d)` piecewise form of `polyReg_quotient_pathIdeal_pathGraph`: when
`n = p * (t + 1) + d` with `d ≤ t` and `1 ≤ t`, `polyReg (R / I_t(L_n)) = p * (t - 1)` if `d < t`,
and `(p + 1) * (t - 1)` if `d = t`. -/
theorem polyReg_quotient_pathIdeal_pathGraph_of_eq_add (K : Type) [Field K]
    {n t p d : ℕ} (ht : 1 ≤ t) (hd : d ≤ t) (hn : n = p * (t + 1) + d) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K ((SimpleGraph.pathGraph n).pathIdeal K t)
        (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph n) t)) =
      if d < t then (((p : ℤ) * ((t : ℤ) - 1) : ℤ) : WithBot ℤ)
      else ((((p : ℤ) + 1) * ((t : ℤ) - 1) : ℤ) : WithBot ℤ) := by
  rw [polyReg_quotient_pathIdeal_pathGraph K ht]
  split_ifs with hlt
  · rw [pathIdealGamma_of_add_lt hlt hn]
  · obtain rfl : d = t := le_antisymm hd (Nat.le_of_not_lt hlt)
    rw [pathIdealGamma_of_add_eq hn]

/-- Boundary cases of `polyReg_quotient_pathIdeal_pathGraph` (`main.tex`, line 264): for any
field `K` and `1 ≤ t`, if `n < t` or `t = 1`, then
`polyReg (K[x_0, ..., x_{n-1}] / I_t(L_n)) = 0` and `pathIdealGamma n t = 0`. -/
theorem polyReg_quotient_pathIdeal_pathGraph_eq_zero_of_lt_or_one (K : Type) [Field K]
    {n t : ℕ} (ht : 1 ≤ t) (h : n < t ∨ t = 1) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K ((SimpleGraph.pathGraph n).pathIdeal K t)
        (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph n) t)) = 0 ∧
      pathIdealGamma n t = 0 := by
  have hgamma : pathIdealGamma n t = 0 :=
    h.elim pathIdealGamma_of_lt (fun h1 ↦ h1 ▸ pathIdealGamma_one_right n)
  exact ⟨by rw [polyReg_quotient_pathIdeal_pathGraph K ht, hgamma, WithBot.coe_zero], hgamma⟩

end PathGraphBaseCase

/-! ### 2. Power-colon identity `(I_t(L_n)^s) : u_{n-t+1} = I_t(L_n)^{s-1}` -/

section PowerColon

private lemma span_monomial_image_pow {V R : Type*} [CommSemiring R]
    (S : Set (V →₀ ℕ)) (k : ℕ) :
    (Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' S)) ^ k =
      Ideal.span ((fun γ : V →₀ ℕ ↦ MvPolynomial.monomial γ (1 : R)) ''
        {γ : V →₀ ℕ | ∃ f : Fin k → V →₀ ℕ, (∀ r, f r ∈ S) ∧ γ = ∑ r, f r}) := by
  induction k with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top]; symm; rw [Ideal.eq_top_iff_one]
      exact MvPolynomial.one_def (R := R) (σ := V) ▸ Ideal.subset_span
        ⟨0, ⟨Fin.elim0, fun r ↦ Fin.elim0 r, (Fin.sum_univ_zero _).symm⟩, rfl⟩
  | succ m ih =>
      rw [pow_succ, ih, MvPolynomial.span_monomial_image_mul_span_monomial_image]
      congr 2; ext γ; simp only [Set.mem_image2, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨γ₁, ⟨f, hf, rfl⟩, α, hα, rfl⟩
        exact ⟨Fin.snoc f α, fun r ↦ Fin.lastCases (by simpa) (fun i ↦ by simpa using hf i) r,
          by rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp only [Fin.snoc_castSucc]⟩
      · rintro ⟨f, hf, rfl⟩
        refine ⟨∑ i : Fin m, f i.castSucc, ⟨fun i ↦ f i.castSucc, fun i ↦ hf i.castSucc, rfl⟩,
          f (Fin.last m), hf (Fin.last m), ?_⟩
        exact (Fin.sum_univ_castSucc f).symm

/-- **Power-colon identity for path ideals of line graphs** (Lemma `\ref{s-1}`,
`[BC23, Lemma 2.1]`): over any commutative semiring `R`, for `1 ≤ t ≤ n` and `1 ≤ s`,
`(I_t(L_n)^s) : u_{n - t + 1} = I_t(L_n)^{s - 1}`. -/
theorem colon_pow_pathIdeal_pathGraph_last (R : Type*) [CommSemiring R] {n t s : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ n) (hs : 1 ≤ s) :
    ((SimpleGraph.pathGraph n).pathIdeal R t ^ s).colon
        {SimpleGraph.pathSegmentMonomial R ht ⟨n - t, Nat.lt_succ_self (n - t)⟩} =
      (SimpleGraph.pathGraph n).pathIdeal R t ^ (s - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [Nat.add_sub_cancel]
  set u := SimpleGraph.pathSegmentMonomial R ht ⟨n - t, Nat.lt_succ_self (n - t)⟩
  set γ₀ := SimpleGraph.pathSegmentExp ht ⟨n - t, Nat.lt_succ_self (n - t)⟩
  have hu_eq : u = MvPolynomial.monomial γ₀ 1 :=
    SimpleGraph.pathSegmentMonomial_eq_monomial R ht _
  have hu_mem : u ∈ (SimpleGraph.pathGraph n).pathIdeal R t :=
    SimpleGraph.pathSegmentMonomial_mem_pathIdeal R ht1 ht _
  refine le_antisymm ?_ fun f hf ↦ ?_
  · let S : Set (Fin n →₀ ℕ) := Set.range (SimpleGraph.pathSegmentExp ht)
    have hI_span : (SimpleGraph.pathGraph n).pathIdeal R t =
        Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' S) :=
      (SimpleGraph.pathIdeal_pathGraph_eq_span R ht1 ht).trans
        (span_range_pathSegmentMonomial_eq R ht le_rfl)
    intro f hf
    change f ∈ ((SimpleGraph.pathGraph n).pathIdeal R t ^ (m + 1)).colon {u} at hf
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, hu_eq, hI_span,
      span_monomial_image_pow, MvPolynomial.mem_ideal_span_monomial_image] at hf
    rw [hI_span, span_monomial_image_pow, MvPolynomial.mem_ideal_span_monomial_image]
    intro β hβ
    have hsupp : γ₀ + β ∈ (MvPolynomial.monomial γ₀ (1 : R) * f).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.mp hβ
    obtain ⟨γ, ⟨g, hgS, rfl⟩, hle⟩ := hf (γ₀ + β) hsupp
    choose k hk using hgS
    have hg_eq : g = fun r ↦ SimpleGraph.pathSegmentExp ht (k r) := funext fun r ↦ (hk r).symm
    subst hg_eq
    obtain ⟨r₀, _, hr₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun r : Fin (m + 1) ↦ (k r).1) Finset.univ_nonempty
    refine ⟨∑ r : Fin m, SimpleGraph.pathSegmentExp ht (k (r₀.succAbove r)),
      ⟨fun r ↦ SimpleGraph.pathSegmentExp ht (k (r₀.succAbove r)),
        fun r ↦ ⟨k (r₀.succAbove r), rfl⟩, rfl⟩, fun v ↦ ?_⟩
    have hv_sum_apply : ∀ (s : Finset (Fin m)) (g : Fin m → Fin n →₀ ℕ),
        (∑ r ∈ s, g r) v = ∑ r ∈ s, g r v :=
      fun s g ↦ map_sum (Finsupp.lapply v : (Fin n →₀ ℕ) →ₗ[ℕ] ℕ) g s
    have hv_le := hle v
    rw [Fin.sum_univ_succAbove (fun r ↦ SimpleGraph.pathSegmentExp ht (k r)) r₀,
      Finsupp.add_apply, Finsupp.add_apply, hv_sum_apply] at hv_le
    rw [hv_sum_apply]
    by_cases hv_mid : v.1 < (k r₀).1 + t
    · have : γ₀ v ≤ SimpleGraph.pathSegmentExp ht (k r₀) v := by
        dsimp [γ₀]; simp only [SimpleGraph.pathSegmentExp_apply]; split_ifs <;> omega
      omega
    · have : (∑ r : Fin m, SimpleGraph.pathSegmentExp ht (k (r₀.succAbove r)) v) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          have hle_r : (k (r₀.succAbove r)).1 ≤ (k r₀).1 :=
            hr₀_max (r₀.succAbove r) (Finset.mem_univ _)
          simp only [SimpleGraph.pathSegmentExp_apply]; split_ifs <;> omega
      omega
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, pow_succ]
    exact Ideal.mul_mem_mul hf hu_mem

end PowerColon

/-! ### 3. Domain-authentic witness over `ℚ` -/

section Witnesses

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma map_rename_pathGraph_two_five (a : ℕ) (ha : a + 2 ≤ 5) :
    Ideal.map (MvPolynomial.rename
        (fun j : Fin 2 ↦ (⟨a + j.1, by omega⟩ : Fin 5))).toRingHom
        ((SimpleGraph.pathGraph 2).pathIdeal ℚ 2) =
      Ideal.span {(MvPolynomial.X ⟨a, by omega⟩ : MvPolynomial (Fin 5) ℚ) *
        MvPolynomial.X ⟨a + 1, by omega⟩} := by
  rw [map_rename_pathIdeal_pathGraph_shift ℚ (by decide) (by decide) ha,
    range_fin_sub_self_add_one, SimpleGraph.pathSegmentMonomial_def, Fin.prod_univ_two]
  rfl

private lemma span_X_mul_X_eq_span_monomial (V R : Type*) [CommSemiring R] (a b : V) :
    Ideal.span {(MvPolynomial.X a : MvPolynomial V R) * MvPolynomial.X b} =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        {Finsupp.single a 1 + Finsupp.single b 1}) := by
  rw [Set.image_singleton, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    mul_one]

/-- Concrete domain-authentic verification over `ℚ`:
1. `pathIdealGamma 5 2 = 2` and `polyReg (ℚ[x_0..x_4] / I_2(L_5)) = 2`;
2. `((SimpleGraph.pathGraph 4).pathIdeal ℚ 2 ^ 2) : (X 2 * X 3) =
   (SimpleGraph.pathGraph 4).pathIdeal ℚ 2`;
3. disjoint monomial ideal support splitting on `Fin 5` for
   `(SimpleGraph.pathGraph 2).pathIdeal ℚ 2` and `(X 3 * X 4)` yields `polyReg = 1 + 1 = 2`;
4. integer evaluation of `pathIdealGamma` at `t = 0` (`pathIdealGamma 3 0 = -4` and
   `pathIdealGamma (3 - 0 - 1) 0 = pathIdealGamma 3 0 - ((0 : ℤ) - 1)`). -/
theorem witness_pathIdealGamma_and_baseCase_rat :
    let f : Fin 2 → Fin 5 := fun j ↦ ⟨0 + j.1, by omega⟩
    let I : Ideal (MvPolynomial (Fin 5) ℚ) :=
      Ideal.map (MvPolynomial.rename f).toRingHom ((SimpleGraph.pathGraph 2).pathIdeal ℚ 2)
    let J : Ideal (MvPolynomial (Fin 5) ℚ) :=
      Ideal.span {(MvPolynomial.X (3 : Fin 5) : MvPolynomial (Fin 5) ℚ) * MvPolynomial.X 4}
    have hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 5) ℚ) :=
      TauCeti.isHomogeneous_map_rename f
        (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ (SimpleGraph.pathGraph 2) 2)
    have hJ_hom : J.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 5) ℚ) :=
      Ideal.homogeneous_span _ _ (by
        rintro _ rfl
        refine ⟨2, ?_⟩
        simpa using SetLike.mul_mem_graded
          (TauCeti.X_mem_mvPolynomialGrade_one (Fin 5) ℚ 3)
          (TauCeti.X_mem_mvPolynomialGrade_one (Fin 5) ℚ 4))
    pathIdealGamma 5 2 = 2 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ ((SimpleGraph.pathGraph 5).pathIdeal ℚ 2)
        (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ (SimpleGraph.pathGraph 5) 2)) = 2 ∧
      ((SimpleGraph.pathGraph 4).pathIdeal ℚ 2 ^ 2).colon
          {SimpleGraph.pathSegmentMonomial ℚ (n := 4) (t := 2) (by decide) ⟨2, by decide⟩} =
        (SimpleGraph.pathGraph 4).pathIdeal ℚ 2 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ (I ⊔ J) (hI_hom.sup hJ_hom)) = 2 ∧
      pathIdealGamma 3 0 = -4 ∧
      pathIdealGamma (3 - 0 - 1) 0 = pathIdealGamma 3 0 - ((0 : ℤ) - 1) := by
  intro f I J hI_hom hJ_hom
  have hI_eq : I = Ideal.span ((fun α : Fin 5 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) ''
      {Finsupp.single (0 : Fin 5) 1 + Finsupp.single (1 : Fin 5) 1}) :=
    (map_rename_pathGraph_two_five 0 (by decide)).trans
      (span_X_mul_X_eq_span_monomial (Fin 5) ℚ 0 1)
  have hJ_eq : J = Ideal.span ((fun α : Fin 5 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) ''
      {Finsupp.single (3 : Fin 5) 1 + Finsupp.single (4 : Fin 5) 1}) :=
    span_X_mul_X_eq_span_monomial (Fin 5) ℚ 3 4
  have hI_mon : MvPolynomial.IsMonomialIdeal I :=
    hI_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hJ_mon : MvPolynomial.IsMonomialIdeal J :=
    hJ_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hdisj : Disjoint (monomialIdealSupport I) (monomialIdealSupport J) := by
    rw [Set.disjoint_left]; intro v hvI hvJ
    have hvI' := monomialIdealSupport_span_monomial_subset hI_eq hvI
    have hvJ' := monomialIdealSupport_span_monomial_subset hJ_eq hvJ
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left, Finset.mem_coe,
      Finsupp.mem_support_iff, Finsupp.add_apply] at hvI' hvJ'
    fin_cases v <;> simp at hvI' hvJ'
  have hbase22 := polyReg_quotient_pathIdeal_pathGraph ℚ (n := 2) (t := 2) (by decide)
  have hJ_reg : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ J
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 5) ℚ hJ_mon)) = 1 := by
    let g : Fin 2 → Fin 5 := fun j ↦ ⟨3 + j.1, by omega⟩
    have hJg : J = Ideal.map (MvPolynomial.rename g).toRingHom
        ((SimpleGraph.pathGraph 2).pathIdeal ℚ 2) :=
      (map_rename_pathGraph_two_five 3 (by decide)).symm
    rw [polyReg_quotientIdealObj_eq _
        (TauCeti.isHomogeneous_map_rename g
          (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ (SimpleGraph.pathGraph 2) 2)) hJg,
      polyReg_map_rename_pathGraph ℚ g
        (fun a b h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h)) _ hbase22]
    rfl
  have hI_reg : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ I
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 5) ℚ hI_mon)) = 1 := by
    rw [polyReg_quotientIdealObj_eq _ hI_hom rfl,
      polyReg_map_rename_pathGraph ℚ f
        (fun a b h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)) hI_hom hbase22]
    rfl
  refine ⟨by decide, ?_, ?_, ?_, by decide, pathIdealGamma_sub_sub_one (by decide : 0 + 1 ≤ 3)⟩
  · rw [polyReg_quotient_pathIdeal_pathGraph ℚ (by decide : 1 ≤ 2)]; rfl
  · simpa using colon_pow_pathIdeal_pathGraph_last ℚ (n := 4) (t := 2) (s := 2)
      (by decide) (by decide) (by decide)
  · have hsplit := polyReg_quotientIdealObj_sup_of_disjoint_monomialIdealSupport
      hI_mon hJ_mon hdisj
    rw [hI_reg, hJ_reg] at hsplit
    exact (polyReg_quotientIdealObj_eq (hI_hom.sup hJ_hom) _ rfl).trans hsplit

end Witnesses

end Papers.arxiv_2305_00670

end
