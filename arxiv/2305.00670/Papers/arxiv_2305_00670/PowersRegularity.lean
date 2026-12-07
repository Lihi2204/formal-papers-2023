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
public import Papers.arxiv_2305_00670.LinePathIdeal
public import Papers.arxiv_2305_00670.GammaAndSplitting
public import Papers.arxiv_2305_00670.BaseCaseAndPowerColon
public import Papers.arxiv_2305_00670.SuffixIdealColons

/-!
# Regularity of Powers of Path Ideals of Line Graphs

Formalizes the main regularity formula and suffix-adjoined regularity formula from Section 3 of
Jiawen Shan and Dancheng Lu, *Regularity of powers of path ideals of line graphs*
(`arXiv:2305.00670v3`, `main.tex`; published version DOI
`10.1080/00927872.2024.2367170`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Building on `SuffixIdealColons`, `BaseCaseAndPowerColon`,
`GammaAndSplitting`, `LinePathIdeal`, and `Defs`:

1. **Castelnuovo–Mumford regularity of powers and suffix-adjoined powers**: proves by induction on
   `s` and upward induction along the colon short exact sequences that for every field `K`,
   `2 ≤ t ≤ n`, and `1 ≤ s`,
   $$\mathrm{reg}\, K[x_0, \dots, x_{n-1}] / I_t(L_n)^s = \Gamma(n, t) + t(s - 1)$$
   (`polyReg_quotient_pathIdeal_pathGraph_pow`), derives the ideal regularity corollary
   `polyReg_pathIdeal_pathGraph_pow`, and proves the suffix-adjoined quotient regularity formula in
   both 0-indexed (`polyReg_quotient_pathIdealAddSuffix`) and 1-indexed
   (`polyReg_quotient_pathIdealAddSuffix_sub_one`) forms, alongside the `m = 0` boundary evaluation
   (`polyReg_quotient_pathIdealAddSuffix_zero`).
2. **Domain-authentic witness over `ℚ`**: evaluates the power and suffix-adjoined regularities on
   `SimpleGraph.pathGraph 5` for `t = 2`, `s = 2` (`n ≥ 2t + 1`) in
   `witness_powersRegularity_five_two_rat`, including sharpness at `m = 0`.

## Main declarations

* `polyReg_quotient_pathIdealAddSuffix_zero`: `m = 0` (`j = 1`) boundary evaluation of
  `pathIdealAddSuffix`.
* `polyReg_quotient_pathIdeal_pathGraph_pow`, `polyReg_pathIdeal_pathGraph_pow`: regularity of
  `R / I_t(L_n)^s` and `I_t(L_n)^s`.
* `polyReg_quotient_pathIdealAddSuffix`, `polyReg_quotient_pathIdealAddSuffix_sub_one`: regularity
  of suffix-adjoined quotients `(I_t(L_n)^s, u_{n-t+1}, \dots, u_j)` for `1 ≤ m` (`2 ≤ j`).
* `witness_powersRegularity_five_two_rat`: concrete `ℚ` witness on `SimpleGraph.pathGraph 5` for
  `t = 2`, `s = 2`.

## Source correspondence

Source file: `main.tex` (`arXiv:2305.00670`, Section 3):

* Theorem `\label{main1}` (lines 319–365), including Equations `\label{B_j}` (lines 343–348),
  `\label{B_{n-t}}` (lines 351–356), and `\label{3.6}` (line 361):
  `polyReg_quotient_pathIdealAddSuffix_zero`, `polyReg_quotient_pathIdeal_pathGraph_pow`,
  `polyReg_pathIdeal_pathGraph_pow`.
* Remark following Theorem `\label{main1}` (lines 368–372):
  `polyReg_quotient_pathIdealAddSuffix`, `polyReg_quotient_pathIdealAddSuffix_sub_one`.

## Formalization Notes

* Line 362 contains a minor typographical slip writing $\Gamma(s, t) + t(s - 1)$ in place of
  $\Gamma(n, t) + t(s - 1)$ inside the inductive chain; the surrounding equations (lines 361 and
  363) use the intended $\Gamma(n, t) + t(s - 1)$.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2305_00670

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-! ### 1. Regularity of powers of `I_t(L_n)` and suffix-adjoined ideals -/

section RegularityOfPowers

private lemma polyReg_quotientIdealObj_congr {V K : Type} [Field K] [Finite V]
    {I J : Ideal (MvPolynomial V K)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V K))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V K)) (h : I = J) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V K I hI) =
      TauCeti.polyReg (TauCeti.quotientIdealObj V K J hJ) :=
  TauCeti.polyReg_of_iso (CategoryTheory.eqToIso (by congr 1))

private lemma pathSegmentMonomial_mem_grade (K : Type) [Field K] {n t : ℕ}
    (ht : t ≤ n) (k : Fin (n - t + 1)) :
    SimpleGraph.pathSegmentMonomial K ht k ∈ TauCeti.mvPolynomialGrade (Fin n) K (t : ℤ) := by
  rw [SimpleGraph.pathSegmentMonomial_eq_monomial]
  simpa [SimpleGraph.pathSegmentExp_degree ht k] using
    TauCeti.monomial_mem_mvPolynomialGrade (Fin n) K (SimpleGraph.pathSegmentExp ht k) (1 : K)

private lemma polyReg_quotientIdealObj_span_X {V K : Type} [Field K] [Finite V] (v : V) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V K
        (Ideal.span {(MvPolynomial.X v : MvPolynomial V K)})
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K (by
          have h : Ideal.span {(MvPolynomial.X v : MvPolynomial V K)} =
              Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
                {Finsupp.single v 1}) := by
            congr 1; simp [MvPolynomial.X]
          exact h ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _))) = 0 := by
  let I : Ideal (MvPolynomial V K) := Ideal.span {MvPolynomial.X v}
  have hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V K) :=
    TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K (by
      have h : I = Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
          {Finsupp.single v 1}) := by
        dsimp [I]; congr 1; simp [MvPolynomial.X]
      exact h ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _)
  have hXv : (MvPolynomial.X v : MvPolynomial V K) ∈ TauCeti.mvPolynomialGrade V K 1 :=
    TauCeti.X_mem_mvPolynomialGrade_one V K v
  have hX0 : (MvPolynomial.X v : MvPolynomial V K) ≠ 0 := MvPolynomial.X_ne_zero v
  have hbot : I ≠ ⊥ := fun hb ↦
    hX0 ((Submodule.eq_bot_iff _).mp hb _ (Ideal.mem_span_singleton_self _))
  have htop : I ≠ ⊤ := fun ht ↦ by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp
      (ht ▸ Submodule.mem_top : (1 : MvPolynomial V K) ∈ I)
    have hc := congrArg MvPolynomial.constantCoeff hg
    simp at hc
  have hadd := TauCeti.polyReg_quotientIdealObj_add_one hI hbot htop
  rw [TauCeti.polyReg_ofIdealObj_span_singleton hXv hX0 hI] at hadd
  cases hq : TauCeti.polyReg (TauCeti.quotientIdealObj V K I hI) with
  | bot => rw [hq, WithBot.bot_add] at hadd; exact absurd hadd WithBot.bot_ne_coe
  | coe c =>
      rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at hadd
      exact WithBot.coe_eq_coe.mpr (by omega)

private lemma polyReg_quotient_pathIdeal_pathGraph_self_pow (K : Type) [Field K] {t s : ℕ}
    (ht : 1 ≤ t) (hs : 1 ≤ s) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin t) K
        ((SimpleGraph.pathGraph t).pathIdeal K t ^ s)
        (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph t) t s)) =
      ((pathIdealGamma t t + (t : ℤ) * ((s : ℤ) - 1) : ℤ) : WithBot ℤ) := by
  let u₀ : MvPolynomial (Fin t) K := SimpleGraph.pathSegmentMonomial K le_rfl ⟨0, by omega⟩
  have hu₀_mem : u₀ ∈ TauCeti.mvPolynomialGrade (Fin t) K (t : ℤ) :=
    pathSegmentMonomial_mem_grade K le_rfl ⟨0, by omega⟩
  have hu₀_pow_mem : u₀ ^ s ∈ TauCeti.mvPolynomialGrade (Fin t) K ((t : ℤ) * (s : ℤ)) := by
    have hpow := SetLike.pow_mem_graded s hu₀_mem
    have hdeg : s • (t : ℤ) = (t : ℤ) * (s : ℤ) := by rw [nsmul_eq_mul, mul_comm]
    exact hdeg ▸ hpow
  have hu₀_pow_ne : u₀ ^ s ≠ 0 :=
    pow_ne_zero s (SimpleGraph.pathSegmentMonomial_ne_zero K le_rfl _)
  have hspan_one : (SimpleGraph.pathGraph t).pathIdeal K t = Ideal.span {u₀} := by
    rw [SimpleGraph.pathIdeal_pathGraph_eq_span K ht le_rfl]
    congr 1
    ext p
    simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hp ↦ ⟨⟨0, by omega⟩, hp.symm⟩⟩
    have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by omega)
    exact (hk0 ▸ hk).symm
  have hspan : (SimpleGraph.pathGraph t).pathIdeal K t ^ s = Ideal.span {u₀ ^ s} := by
    rw [hspan_one, Ideal.span_singleton_pow]
  have hhom : (Ideal.span {u₀ ^ s}).IsHomogeneous (TauCeti.mvPolynomialGrade (Fin t) K) :=
    hspan ▸ isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph t) t s
  have hbot : Ideal.span {u₀ ^ s} ≠ ⊥ := fun hb ↦
    hu₀_pow_ne ((Submodule.eq_bot_iff _).mp hb _ (Ideal.mem_span_singleton_self _))
  have htop : Ideal.span {u₀ ^ s} ≠ ⊤ := fun htop_eq ↦
    SimpleGraph.pathIdeal_ne_top K (SimpleGraph.pathGraph t) t
      (eq_top_iff.mpr (htop_eq ▸ hspan ▸ Ideal.pow_le_self (by omega)))
  have hadd := TauCeti.polyReg_quotientIdealObj_add_one hhom hbot htop
  rw [TauCeti.polyReg_ofIdealObj_span_singleton hu₀_pow_mem hu₀_pow_ne hhom] at hadd
  rw [polyReg_quotientIdealObj_congr _ hhom hspan, pathIdealGamma_self]
  cases hq : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin t) K (Ideal.span {u₀ ^ s}) hhom) with
  | bot => rw [hq, WithBot.bot_add] at hadd; exact absurd hadd WithBot.bot_ne_coe
  | coe c =>
      rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at hadd
      refine WithBot.coe_eq_coe.mpr ?_
      have hc : c = (t : ℤ) * (s : ℤ) - 1 := by omega
      rw [hc]
      ring

private lemma polyReg_colon_pathIdealAddSuffix_succ_eq (K : Type) [Field K] {n t s m : ℕ}
    (ht : 2 ≤ t) (htn : t ≤ n) (hs : 2 ≤ s) (hm : m < n - t)
    (ih : ∀ {n' : ℕ}, t ≤ n' →
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n') K
          ((SimpleGraph.pathGraph n').pathIdeal K t ^ (s - 1))
          (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n') t (s - 1))) =
        ((pathIdealGamma n' t + (t : ℤ) * (((s - 1 : ℕ) : ℤ) - 1) : ℤ) : WithBot ℤ)) :
    let u := SimpleGraph.pathSegmentMonomial K htn ⟨m, by omega⟩
    let hu : u ∈ TauCeti.mvPolynomialGrade (Fin n) K (t : ℤ) :=
      pathSegmentMonomial_mem_grade K htn ⟨m, by omega⟩
    let hI := isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix K htn s (m + 1)
    TauCeti.polyReg ((TauCeti.quotientIdealObj (Fin n) K
        ((pathIdealAddSuffix K htn s (m + 1)).colon {u})
        (hI.colon_singleton ⟨(t : ℤ), hu⟩)).shiftObj (t : ℤ)) =
      ((pathIdealGamma (m + t) t + pathIdealGamma (n - (m + t + 1)) t +
          (t : ℤ) * ((s : ℤ) - 1) : ℤ) : WithBot ℤ) := by
  intro u hu hI
  have ht1 : 1 ≤ t := by omega
  let fPre : Fin (m + t) → Fin n := fun i ↦ ⟨i.1, by omega⟩
  have hfPre : Function.Injective fPre := fun a b hab ↦
    Fin.ext (by simpa [fPre] using congrArg Fin.val hab)
  let gSuf : Fin (n - (m + t + 1)) → Fin n := fun j ↦ ⟨m + t + 1 + j.1, by omega⟩
  have hgSuf : Function.Injective gSuf := fun a b hab ↦ Fin.ext (by
    have hval := congrArg Fin.val hab; dsimp [gSuf] at hval; omega)
  let vm : Fin n := ⟨m + t, by omega⟩
  let I₁ : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.map (MvPolynomial.rename fPre).toRingHom
      ((SimpleGraph.pathGraph (m + t)).pathIdeal K t) ^ (s - 1)
  let I₂ : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.map (MvPolynomial.rename gSuf).toRingHom
      ((SimpleGraph.pathGraph (n - (m + t + 1))).pathIdeal K t)
  let I₃ : Ideal (MvPolynomial (Fin n) K) := Ideal.span {MvPolynomial.X vm}
  have hI₁_mon : MvPolynomial.IsMonomialIdeal I₁ :=
    (isMonomialIdeal_map_rename
      (SimpleGraph.isMonomialIdeal_pathIdeal K (SimpleGraph.pathGraph (m + t)) t) fPre).pow
      (s - 1)
  have hI₂_mon : MvPolynomial.IsMonomialIdeal I₂ :=
    isMonomialIdeal_map_rename
      (SimpleGraph.isMonomialIdeal_pathIdeal K (SimpleGraph.pathGraph (n - (m + t + 1))) t) gSuf
  have hI₃_mon : MvPolynomial.IsMonomialIdeal I₃ := by
    have h : I₃ = Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        {Finsupp.single vm 1}) := by
      dsimp [I₃]; congr 1; simp [MvPolynomial.X]
    exact h ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hsupp₁ : monomialIdealSupport I₁ ⊆ {w : Fin n | w.1 < m + t} := by
    refine (monomialIdealSupport_pow_subset
      (isMonomialIdeal_map_rename
        (SimpleGraph.isMonomialIdeal_pathIdeal K (SimpleGraph.pathGraph (m + t)) t) fPre)
      (s - 1)).trans ?_
    refine (monomialIdealSupport_map_rename_subset
      (SimpleGraph.isMonomialIdeal_pathIdeal K (SimpleGraph.pathGraph (m + t)) t) fPre).trans ?_
    rintro _ ⟨i, rfl⟩
    exact i.2
  have hsupp₂ : monomialIdealSupport I₂ ⊆ {w : Fin n | m + t + 1 ≤ w.1} := by
    refine (monomialIdealSupport_map_rename_subset
      (SimpleGraph.isMonomialIdeal_pathIdeal K (SimpleGraph.pathGraph (n - (m + t + 1))) t)
      gSuf).trans ?_
    rintro _ ⟨j, rfl⟩
    dsimp [gSuf]
    omega
  have hsupp₃ : monomialIdealSupport I₃ ⊆ {vm} :=
    monomialIdealSupport_span_X_subset vm
  have hdisj₁₂ : Disjoint (monomialIdealSupport I₁) (monomialIdealSupport I₂) := by
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have h₁ : w.1 < m + t := hsupp₁ hw₁
    have h₂ : m + t + 1 ≤ w.1 := hsupp₂ hw₂
    omega
  have hdisj₁₂₃ : Disjoint (monomialIdealSupport (I₁ ⊔ I₂)) (monomialIdealSupport I₃) := by
    rw [Set.disjoint_left]
    intro w hw₁₂ hw₃
    have h₃ : w = vm := hsupp₃ hw₃
    subst h₃
    rcases monomialIdealSupport_sup_subset hI₁_mon hI₂_mon hw₁₂ with hw₁ | hw₂
    · have h₁ : vm.1 < m + t := hsupp₁ hw₁
      dsimp [vm] at h₁; omega
    · have h₂ : m + t + 1 ≤ vm.1 := hsupp₂ hw₂
      dsimp [vm] at h₂; omega
  have hreg₁ : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K I₁
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin n) K hI₁_mon)) =
      ((pathIdealGamma (m + t) t + (t : ℤ) * (((s - 1 : ℕ) : ℤ) - 1) : ℤ) : WithBot ℤ) := by
    have hmap_pow : I₁ = Ideal.map (MvPolynomial.rename fPre).toRingHom
        ((SimpleGraph.pathGraph (m + t)).pathIdeal K t ^ (s - 1)) :=
      (Ideal.map_pow _ _ (s - 1)).symm
    rw [polyReg_quotientIdealObj_congr _
        (TauCeti.isHomogeneous_map_rename fPre
          (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K
            (SimpleGraph.pathGraph (m + t)) t (s - 1)))
        hmap_pow,
      polyReg_quotientIdealObj_rename_of_injective hfPre
        ((SimpleGraph.pathGraph (m + t)).pathIdeal K t ^ (s - 1))
        (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph (m + t)) t (s - 1)),
      ih (by omega : t ≤ m + t)]
  have hreg₂ : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K I₂
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin n) K hI₂_mon)) =
      (pathIdealGamma (n - (m + t + 1)) t : WithBot ℤ) := by
    rw [polyReg_quotientIdealObj_congr _
        (TauCeti.isHomogeneous_map_rename gSuf
          (isHomogeneous_mvPolynomialGrade_pathIdeal K
            (SimpleGraph.pathGraph (n - (m + t + 1))) t)) rfl,
      polyReg_quotientIdealObj_rename_of_injective hgSuf
        ((SimpleGraph.pathGraph (n - (m + t + 1))).pathIdeal K t)
        (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph (n - (m + t + 1))) t),
      polyReg_quotient_pathIdeal_pathGraph K ht1]
  have hreg₃ : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K I₃
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin n) K hI₃_mon)) = 0 :=
    polyReg_quotientIdealObj_span_X vm
  have hcol_eq : (pathIdealAddSuffix K htn s (m + 1)).colon {u} = I₁ ⊔ I₂ ⊔ I₃ :=
    colon_pathIdealAddSuffix_succ K ht1 htn (by omega : 1 ≤ s) hm
  have hcol_reg : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K
      ((pathIdealAddSuffix K htn s (m + 1)).colon {u}) (hI.colon_singleton ⟨(t : ℤ), hu⟩)) =
      ((pathIdealGamma (m + t) t + (t : ℤ) * (((s - 1 : ℕ) : ℤ) - 1) +
          pathIdealGamma (n - (m + t + 1)) t : ℤ) : WithBot ℤ) := by
    rw [polyReg_quotientIdealObj_congr _
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin n) K
          ((hI₁_mon.sup hI₂_mon).sup hI₃_mon))
        hcol_eq,
      polyReg_quotientIdealObj_sup_of_disjoint_monomialIdealSupport (hI₁_mon.sup hI₂_mon)
        hI₃_mon hdisj₁₂₃,
      polyReg_quotientIdealObj_sup_of_disjoint_monomialIdealSupport hI₁_mon hI₂_mon hdisj₁₂,
      hreg₁, hreg₂, hreg₃, add_zero, ← WithBot.coe_add]
  have : Module.Finite (MvPolynomial (Fin n) K)
      ((TauCeti.quotientIdealObj (Fin n) K ((pathIdealAddSuffix K htn s (m + 1)).colon {u})
        (hI.colon_singleton ⟨(t : ℤ), hu⟩)).shiftObj (t : ℤ)) :=
    inferInstanceAs (Module.Finite (MvPolynomial (Fin n) K)
      (MvPolynomial (Fin n) K ⧸ (pathIdealAddSuffix K htn s (m + 1)).colon {u}))
  rw [TauCeti.polyReg_shiftObj, hcol_reg, ← WithBot.coe_add]
  refine WithBot.coe_eq_coe.mpr ?_
  have hs_cast : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
  rw [hs_cast]
  ring

/-- At `m = 0` (`1 ≤ t ≤ n`, `1 ≤ s`), `pathIdealAddSuffix K hn s 0` equals
`(SimpleGraph.pathGraph n).pathIdeal K t`, so its quotient regularity is `pathIdealGamma n t`.
-/
theorem polyReg_quotient_pathIdealAddSuffix_zero (K : Type) [Field K] {n t s : ℕ}
    (ht1 : 1 ≤ t) (hn : t ≤ n) (hs : 1 ≤ s) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K (pathIdealAddSuffix K hn s 0)
        (isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix K hn s 0)) =
      (pathIdealGamma n t : WithBot ℤ) := by
  rw [polyReg_quotientIdealObj_congr _
      (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph n) t)
      (pathIdealAddSuffix_zero K ht1 hn hs),
    polyReg_quotient_pathIdeal_pathGraph K ht1]

private lemma polyReg_quotient_pathIdealAddSuffix_aux (K : Type) [Field K] {t : ℕ} (ht : 2 ≤ t) :
    ∀ (s : ℕ), 1 ≤ s → ∀ {n : ℕ} (hn : t ≤ n) (m : ℕ), 1 ≤ m → m ≤ n - t + 1 →
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K (pathIdealAddSuffix K hn s m)
          (isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix K hn s m)) =
        ((pathIdealGamma n t + (t : ℤ) * ((s : ℤ) - 1) : ℤ) : WithBot ℤ) := by
  have ht1 : 1 ≤ t := by omega
  intro s hs
  induction s with
  | zero => omega
  | succ s' ih =>
      rcases Nat.eq_zero_or_pos s' with rfl | hs'
      · intro n hn m _ _
        rw [polyReg_quotientIdealObj_congr _
            (isHomogeneous_mvPolynomialGrade_pathIdeal K (SimpleGraph.pathGraph n) t)
            (pathIdealAddSuffix_one_left K ht1 hn m),
          polyReg_quotient_pathIdeal_pathGraph K ht1]
        congr 1
        simp
      · intro n hn
        have ih_pow : ∀ {n' : ℕ}, t ≤ n' →
            TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n') K
                ((SimpleGraph.pathGraph n').pathIdeal K t ^ s')
                (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K
                  (SimpleGraph.pathGraph n') t s')) =
              ((pathIdealGamma n' t + (t : ℤ) * ((s' : ℤ) - 1) : ℤ) : WithBot ℤ) := by
          intro n' hn'
          have hsub := ih hs' hn' (n' - t + 1) (by omega) le_rfl
          rwa [polyReg_quotientIdealObj_congr _
            (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n') t s')
            (pathIdealAddSuffix_sub_add_one K hn' s')] at hsub
        rcases eq_or_lt_of_le hn with rfl | htn_lt
        · intro m hm1 hm_le
          obtain rfl : m = t - t + 1 := by omega
          rw [polyReg_quotientIdealObj_congr _
              (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K
                (SimpleGraph.pathGraph t) t (s' + 1))
              (pathIdealAddSuffix_sub_add_one K le_rfl (s' + 1)),
            polyReg_quotient_pathIdeal_pathGraph_self_pow K ht1 (by omega : 1 ≤ s' + 1)]
        · intro m hm1 hm_le
          induction m with
          | zero => omega
          | succ k ih_m =>
              let u := SimpleGraph.pathSegmentMonomial K hn ⟨k, by omega⟩
              have hu : u ∈ TauCeti.mvPolynomialGrade (Fin n) K (t : ℤ) :=
                pathSegmentMonomial_mem_grade K hn ⟨k, by omega⟩
              let hIk := isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix K hn (s' + 1) (k + 1)
              let SC := TauCeti.colonShortComplex hu hIk
              have hSC : SC.ShortExact := TauCeti.colonShortComplex_shortExact hu hIk
              have hX₃_eq : TauCeti.polyReg SC.X₃ =
                  TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K
                    (pathIdealAddSuffix K hn (s' + 1) k)
                    (isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix K hn (s' + 1) k)) :=
                polyReg_quotientIdealObj_congr _ _
                  (pathIdealAddSuffix_eq_sup K hn (s' + 1) (by omega : k < n - t + 1)).symm
              rcases Nat.eq_zero_or_pos k with rfl | hk_pos
              · have hX₁_eq : TauCeti.polyReg SC.X₁ =
                    ((pathIdealGamma n t + (t : ℤ) * (((s' + 1 : ℕ) : ℤ) - 1) : ℤ) :
                      WithBot ℤ) := by
                  have hcol := polyReg_colon_pathIdealAddSuffix_succ_eq K ht hn
                    (by omega : 2 ≤ s' + 1) (by omega : 0 < n - t) (fun hn' ↦ by
                      simpa [Nat.add_sub_cancel] using ih_pow hn')
                  rw [hcol, Nat.zero_add, ← Nat.sub_sub, pathIdealGamma_self t,
                    pathIdealGamma_sub_sub_one (by omega : t + 1 ≤ n)]
                  exact WithBot.coe_eq_coe.mpr (by ring)
                have hX₃_zero : TauCeti.polyReg SC.X₃ = (pathIdealGamma n t : WithBot ℤ) :=
                  hX₃_eq.trans
                    (polyReg_quotient_pathIdealAddSuffix_zero K ht1 hn (by omega : 1 ≤ s' + 1))
                have hlt : TauCeti.polyReg SC.X₃ + 1 < TauCeti.polyReg SC.X₁ := by
                  rw [hX₃_zero, hX₁_eq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_lt_coe]
                  have hmul : (2 : ℤ) ≤ (t : ℤ) * (((s' + 1 : ℕ) : ℤ) - 1) := by
                    have htZ : (2 : ℤ) ≤ (t : ℤ) := by omega
                    have hsZ : (1 : ℤ) ≤ ((s' + 1 : ℕ) : ℤ) - 1 := by omega
                    nlinarith
                  omega
                exact (TauCeti.polyReg_X₂_eq_X₁_of_X₃_add_one_lt hSC hlt).trans hX₁_eq
              · have hX₃_ind : TauCeti.polyReg SC.X₃ =
                    ((pathIdealGamma n t + (t : ℤ) * (((s' + 1 : ℕ) : ℤ) - 1) : ℤ) :
                      WithBot ℤ) :=
                  hX₃_eq.trans (ih_m hk_pos (by omega))
                rcases lt_or_eq_of_le (by omega : k ≤ n - t) with hk_lt | rfl
                · have hX₁_le : TauCeti.polyReg SC.X₁ ≤ TauCeti.polyReg SC.X₃ := by
                    have hcol := polyReg_colon_pathIdealAddSuffix_succ_eq K ht hn
                      (by omega : 2 ≤ s' + 1) hk_lt (fun hn' ↦ by
                        simpa [Nat.add_sub_cancel] using ih_pow hn')
                    rw [hcol, hX₃_ind, WithBot.coe_le_coe]
                    have hgamma := pathIdealGamma_add_le_add_add_one (k + t) (n - (k + t + 1)) t
                    have hsum_n : (k + t) + (n - (k + t + 1)) + 1 = n := by omega
                    rw [hsum_n] at hgamma
                    omega
                  exact (TauCeti.polyReg_X₂_eq_X₃_of_X₁_le hSC hX₁_le).trans hX₃_ind
                · have hcol_last : (pathIdealAddSuffix K hn (s' + 1) (n - t + 1)).colon {u} =
                      (SimpleGraph.pathGraph n).pathIdeal K t ^ s' := by
                    rw [pathIdealAddSuffix_sub_add_one]
                    simpa [u] using colon_pow_pathIdeal_pathGraph_last K ht1 hn
                      (by omega : 1 ≤ s' + 1)
                  have hX₁_eq : TauCeti.polyReg SC.X₁ = TauCeti.polyReg SC.X₃ := by
                    have : Module.Finite (MvPolynomial (Fin n) K)
                        ((TauCeti.quotientIdealObj (Fin n) K
                          ((pathIdealAddSuffix K hn (s' + 1) (n - t + 1)).colon {u})
                          (hIk.colon_singleton ⟨(t : ℤ), hu⟩)).shiftObj (t : ℤ)) :=
                      inferInstanceAs (Module.Finite (MvPolynomial (Fin n) K)
                        (MvPolynomial (Fin n) K ⧸
                          (pathIdealAddSuffix K hn (s' + 1) (n - t + 1)).colon {u}))
                    change TauCeti.polyReg ((TauCeti.quotientIdealObj (Fin n) K
                      ((pathIdealAddSuffix K hn (s' + 1) (n - t + 1)).colon {u})
                      (hIk.colon_singleton ⟨(t : ℤ), hu⟩)).shiftObj (t : ℤ)) = _
                    rw [TauCeti.polyReg_shiftObj,
                      polyReg_quotientIdealObj_congr _
                        (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K
                          (SimpleGraph.pathGraph n) t s')
                        hcol_last,
                      ih_pow hn, hX₃_ind, ← WithBot.coe_add]
                    refine WithBot.coe_eq_coe.mpr ?_
                    push_cast
                    ring
                  exact (TauCeti.polyReg_X₂_eq_X₃_of_X₁_le hSC hX₁_eq.le).trans hX₃_ind

/-- **Castelnuovo–Mumford regularity of powers of path ideals of line graphs** (Theorem
`\label{main1}`): for any field `K` and integers `n, t, s : ℕ` with `2 ≤ t`, `t ≤ n`, and
`1 ≤ s`, the quotient of `MvPolynomial (Fin n) K` by `(SimpleGraph.pathGraph n).pathIdeal K t ^ s`
has regularity `pathIdealGamma n t + t * (s - 1)`. -/
theorem polyReg_quotient_pathIdeal_pathGraph_pow (K : Type) [Field K] {n t s : ℕ}
    (ht : 2 ≤ t) (hn : t ≤ n) (hs : 1 ≤ s) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K
        ((SimpleGraph.pathGraph n).pathIdeal K t ^ s)
        (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s)) =
      ((pathIdealGamma n t + (t : ℤ) * ((s : ℤ) - 1) : ℤ) : WithBot ℤ) := by
  have h := polyReg_quotient_pathIdealAddSuffix_aux K ht s hs hn (n - t + 1) (by omega) le_rfl
  rwa [polyReg_quotientIdealObj_congr _
    (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s)
    (pathIdealAddSuffix_sub_add_one K hn s)] at h

/-- **Ideal-form Castelnuovo–Mumford regularity of powers of path ideals of line graphs**: for any
field `K` and integers `n, t, s : ℕ` with `2 ≤ t`, `t ≤ n`, and `1 ≤ s`, the graded ideal
`(SimpleGraph.pathGraph n).pathIdeal K t ^ s` has regularity
`pathIdealGamma n t + t * (s - 1) + 1`. -/
theorem polyReg_pathIdeal_pathGraph_pow (K : Type) [Field K] {n t s : ℕ}
    (ht : 2 ≤ t) (hn : t ≤ n) (hs : 1 ≤ s) :
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin n) K ((SimpleGraph.pathGraph n).pathIdeal K t ^ s)
        (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s)) =
      ((pathIdealGamma n t + (t : ℤ) * ((s : ℤ) - 1) + 1 : ℤ) : WithBot ℤ) := by
  let I : Ideal (MvPolynomial (Fin n) K) := (SimpleGraph.pathGraph n).pathIdeal K t ^ s
  have hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin n) K) :=
    isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s
  have u0_mem : SimpleGraph.pathSegmentMonomial K hn ⟨0, Nat.zero_lt_succ _⟩ ^ s ∈ I :=
    Ideal.pow_mem_pow (SimpleGraph.pathSegmentMonomial_mem_pathIdeal K (by omega) hn _) s
  have u0_ne : SimpleGraph.pathSegmentMonomial K hn ⟨0, Nat.zero_lt_succ _⟩ ^ s ≠ 0 :=
    pow_ne_zero s (SimpleGraph.pathSegmentMonomial_ne_zero K hn _)
  have hbot : I ≠ ⊥ := fun hb ↦ u0_ne ((Submodule.eq_bot_iff _).mp hb _ u0_mem)
  have htop : I ≠ ⊤ := fun ht_eq ↦
    SimpleGraph.pathIdeal_ne_top K (SimpleGraph.pathGraph n) t
      (eq_top_iff.mpr (ht_eq ▸ Ideal.pow_le_self (by omega)))
  rw [← TauCeti.polyReg_quotientIdealObj_add_one hI hbot htop,
    polyReg_quotient_pathIdeal_pathGraph_pow K ht hn hs, ← WithBot.coe_one, ← WithBot.coe_add]

/-- **Suffix-adjoined quotient regularity (0-indexed cutoff `1 ≤ m`)**: for any field `K`,
`2 ≤ t ≤ n`, `1 ≤ s`, and `1 ≤ m`, adjoining to `(SimpleGraph.pathGraph n).pathIdeal K t ^ s`
all contiguous `t`-segment generators with 0-indexed start `m ≤ k.1` preserves the quotient
regularity `pathIdealGamma n t + t * (s - 1)` (for `m > n - t` the adjoined set is empty and the
ideal equals `(SimpleGraph.pathGraph n).pathIdeal K t ^ s`). -/
theorem polyReg_quotient_pathIdealAddSuffix (K : Type) [Field K] {n t s m : ℕ}
    (ht : 2 ≤ t) (hn : t ≤ n) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K (pathIdealAddSuffix K hn s m)
        (isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix K hn s m)) =
      ((pathIdealGamma n t + (t : ℤ) * ((s : ℤ) - 1) : ℤ) : WithBot ℤ) := by
  by_cases hm_le : m ≤ n - t + 1
  · exact polyReg_quotient_pathIdealAddSuffix_aux K ht s hs hn m hm hm_le
  · rw [polyReg_quotientIdealObj_congr _
        (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s)
        (pathIdealAddSuffix_of_gt K hn s (by omega : n - t < m)),
      polyReg_quotient_pathIdeal_pathGraph_pow K ht hn hs]

/-- **Suffix-adjoined quotient regularity (1-indexed cutoff `2 ≤ j`)**: for any field `K`,
`2 ≤ t ≤ n`, `1 ≤ s`, and `2 ≤ j`, the quotient of `MvPolynomial (Fin n) K` by
`pathIdealAddSuffix K hn s (j - 1)` (which for `2 ≤ j ≤ n - t + 1` adjoins the 1-indexed suffix
generators `u_{n - t + 1}, ..., u_j` to `I_t(L_n)^s`) has regularity
`pathIdealGamma n t + t * (s - 1)`. -/
theorem polyReg_quotient_pathIdealAddSuffix_sub_one (K : Type) [Field K] {n t s j : ℕ}
    (ht : 2 ≤ t) (hn : t ≤ n) (hs : 1 ≤ s) (hj : 2 ≤ j) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K (pathIdealAddSuffix K hn s (j - 1))
        (isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix K hn s (j - 1))) =
      ((pathIdealGamma n t + (t : ℤ) * ((s : ℤ) - 1) : ℤ) : WithBot ℤ) :=
  polyReg_quotient_pathIdealAddSuffix K ht hn hs (by omega : 1 ≤ j - 1)

end RegularityOfPowers

/-! ### 2. Domain-authentic witness over `ℚ` -/

section Witnesses

/-- Concrete domain-authentic verification over `ℚ` on `SimpleGraph.pathGraph 5` with `t = 2`,
`s = 2` (`n = 5 ≥ 2 * t + 1 = 5`):
1. `polyReg (ℚ[x_0..x_4] / I_2(L_5)^2) = 4` and `polyReg (I_2(L_5)^2) = 5`;
2. every proper non-full suffix ideal `pathIdealAddSuffix ℚ _ 2 m` for `m ∈ {1, 2, 3}` (1-indexed
   `j ∈ {2, 3, 4}`) has quotient regularity `4`;
3. at `m = 0` (`j = 1`, adjoining all four generators `u_0, u_1, u_2, u_3`), the quotient
   regularity drops to `2 ≠ 4`, confirming sharpness of `1 ≤ m` (`2 ≤ j`). -/
theorem witness_powersRegularity_five_two_rat :
    let hn : 2 ≤ 5 := by decide
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ
        ((SimpleGraph.pathGraph 5).pathIdeal ℚ 2 ^ 2)
        (isHomogeneous_mvPolynomialGrade_pathIdeal_pow ℚ (SimpleGraph.pathGraph 5) 2 2)) = 4 ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 5) ℚ
        ((SimpleGraph.pathGraph 5).pathIdeal ℚ 2 ^ 2)
        (isHomogeneous_mvPolynomialGrade_pathIdeal_pow ℚ (SimpleGraph.pathGraph 5) 2 2)) = 5 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ (pathIdealAddSuffix ℚ hn 2 3)
        (isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix ℚ hn 2 3)) = 4 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ (pathIdealAddSuffix ℚ hn 2 2)
        (isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix ℚ hn 2 2)) = 4 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ (pathIdealAddSuffix ℚ hn 2 1)
        (isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix ℚ hn 2 1)) = 4 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ (pathIdealAddSuffix ℚ hn 2 0)
        (isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix ℚ hn 2 0)) = 2 := by
  intro hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [polyReg_quotient_pathIdeal_pathGraph_pow ℚ (by decide) hn (by decide)]; decide
  · rw [polyReg_pathIdeal_pathGraph_pow ℚ (by decide) hn (by decide)]; decide
  · rw [polyReg_quotient_pathIdealAddSuffix ℚ (by decide) hn (by decide) (by decide)]; decide
  · rw [polyReg_quotient_pathIdealAddSuffix ℚ (by decide) hn (by decide) (by decide)]; decide
  · rw [polyReg_quotient_pathIdealAddSuffix ℚ (by decide) hn (by decide) (by decide)]; decide
  · rw [polyReg_quotient_pathIdealAddSuffix_zero ℚ (by decide) hn (by decide)]; decide

end Witnesses

end Papers.arxiv_2305_00670

end
