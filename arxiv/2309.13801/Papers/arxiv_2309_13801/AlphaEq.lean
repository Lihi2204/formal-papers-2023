module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria J. D. Lima and Flávio L. C. de Moura,
   "A Formalized Extension of the Substitution Lemma in Coq", arXiv:2309.13801 (v1),
   https://arxiv.org/abs/2309.13801, EPTCS 389, 2023, pp. 80-95, doi:10.4204/EPTCS.389.7.
   Original paper copyright (c) 2023 Maria J. D. Lima and Flávio L. C. de Moura, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2309_13801.Syntax

/-!
# $\alpha$-Equivalence for Nominal $\lambda$-Terms with Explicit Substitutions

This module formalizes the inductive $\alpha$-equivalence relation
`Papers.arxiv_2309_13801.AlphaEq` on nominal $\lambda$-terms with explicit substitutions, proves
that it is an equivalence relation, preserves term size and free variables, is stable under
swapping, and satisfies the swap reduction and swap merging lemmas, following Section 2.2 of
Maria J. D. Lima and Flávio L. C. de Moura, *A Formalized Extension of the Substitution Lemma in
Coq* (`arXiv:2309.13801`).

## Main declarations

- `Papers.arxiv_2309_13801.AlphaEq`: inductive $\alpha$-equivalence relation `aeq` on
  `Papers.arxiv_2309_13801.Term` with constructors `var`, `abs_same`, `abs_diff`, `app`,
  `sub_same`, and `sub_diff`.
- `Papers.arxiv_2309_13801.AlphaEq.size_eq`: $\alpha$-equivalent terms have the same size
  (`aeq_size`).
- `Papers.arxiv_2309_13801.AlphaEq.fv_eq`: $\alpha$-equivalent terms have the exact same finite set
  of free variables (`aeq_fv_nom`, and simultaneously discharging `Eq_implies_equality`
  constructively via `Finset.ext`).
- `Papers.arxiv_2309_13801.AlphaEq.refl`, `Papers.arxiv_2309_13801.AlphaEq.symm`,
  `Papers.arxiv_2309_13801.AlphaEq.trans`, `Papers.arxiv_2309_13801.equivalence_alphaEq`:
  $\alpha$-equivalence is an equivalence relation.
- `Papers.arxiv_2309_13801.AlphaEq.swap`, `Papers.arxiv_2309_13801.alphaEq_swap_iff`: stability of
  $\alpha$-equivalence under atom swapping (`aeq_swap`).
- `Papers.arxiv_2309_13801.Term.swap_reduction`: swapping two variables not free in $t$ yields an
  $\alpha$-equivalent term (`swap_reduction`).
- `Papers.arxiv_2309_13801.Term.aeq_swap_swap`: merging two swaps with a common non-free variable
  (`aeq_swap_swap`).

## Source correspondence

Corresponds to Section 2.2 of `mourafrom2023.tex` (`lines 315–413`):
- `aeq` (`lines 346–362`): `Papers.arxiv_2309_13801.AlphaEq`
- Equivalence relation (`line 365`): `Papers.arxiv_2309_13801.AlphaEq.refl`,
  `Papers.arxiv_2309_13801.AlphaEq.symm`, `Papers.arxiv_2309_13801.AlphaEq.trans`,
  `Papers.arxiv_2309_13801.equivalence_alphaEq`
- `aeq_size` (`line 369`): `Papers.arxiv_2309_13801.AlphaEq.size_eq`
- `aeq_fv_nom` (`line 372`) & `Eq_implies_equality` (`line 560`):
  `Papers.arxiv_2309_13801.AlphaEq.fv_eq`
- `aeq_swap` (`line 380`): `Papers.arxiv_2309_13801.alphaEq_swap_iff`
- `swap_reduction` (`line 388`): `Papers.arxiv_2309_13801.Term.swap_reduction`
- `aeq_swap_swap` (`line 396`): `Papers.arxiv_2309_13801.Term.aeq_swap_swap`
-/

@[expose] public section

namespace Papers.arxiv_2309_13801

open Term

/-- Inductive $\alpha$-equivalence relation `aeq` on nominal $\lambda$-terms with explicit
substitutions. Two terms are $\alpha$-equivalent if they agree up to capture-avoiding renaming of
bound variables in abstractions and explicit substitutions. -/
inductive AlphaEq : Term → Term → Prop
  /-- Reflexivity on variables (`aeq_var`). -/
  | var (x : Atom) : AlphaEq (Term.var x) (Term.var x)
  /-- Abstraction congruence with identical binders (`aeq_abs_same`). -/
  | abs_same (x : Atom) {t1 t2 : Term} :
      AlphaEq t1 t2 → AlphaEq (Term.abs x t1) (Term.abs x t2)
  /-- Abstraction congruence with distinct binders (`aeq_abs_diff`). -/
  | abs_diff {x y : Atom} {t1 t2 : Term} :
      x ≠ y → x ∉ t2.fv → AlphaEq t1 (Term.swap y x t2) →
      AlphaEq (Term.abs x t1) (Term.abs y t2)
  /-- Application congruence (`aeq_app`). -/
  | app {t1 t2 t1' t2' : Term} :
      AlphaEq t1 t1' → AlphaEq t2 t2' → AlphaEq (Term.app t1 t2) (Term.app t1' t2')
  /-- Explicit substitution congruence with identical binders (`aeq_sub_same`). -/
  | sub_same {t1 t2 t1' t2' : Term} (x : Atom) :
      AlphaEq t1 t1' → AlphaEq t2 t2' →
      AlphaEq (Term.sub t1 x t2) (Term.sub t1' x t2')
  /-- Explicit substitution congruence with distinct binders (`aeq_sub_diff`). -/
  | sub_diff {t1 t2 t1' t2' : Term} {x y : Atom} :
      AlphaEq t2 t2' → x ≠ y → x ∉ t1'.fv → AlphaEq t1 (Term.swap y x t1') →
      AlphaEq (Term.sub t1 x t2) (Term.sub t1' y t2')

namespace AlphaEq

/-- $\alpha$-equivalent terms have the same syntactic size (`aeq_size`). -/
theorem size_eq {t1 t2 : Term} (h : AlphaEq t1 t2) : t1.size = t2.size := by
  induction h with
  | var x => rfl
  | abs_same x _ ih => simp [ih]
  | abs_diff _ _ _ ih => simp [ih]
  | app _ _ ih1 ih2 => simp [ih1, ih2]
  | sub_same x _ _ ih1 ih2 => simp [ih1, ih2]
  | sub_diff _ _ _ _ ih2 ih1 => simp [ih1, ih2]

/-- $\alpha$-equivalent terms have the exact same finite set of free variables
(`aeq_fv_nom`, simultaneously proving `Eq_implies_equality` without any extra axiom). -/
theorem fv_eq {t1 t2 : Term} (h : AlphaEq t1 t2) : t1.fv = t2.fv := by
  induction h with
  | var x => rfl
  | abs_same x _ ih => simp [ih]
  | @abs_diff x y t1 t2 hxy hx _ ih =>
    ext a
    simp only [fv_abs, Finset.mem_erase, ih, mem_fv_swap_iff]
    constructor
    · rintro ⟨hax, ha⟩
      by_cases hay : a = y
      · subst hay
        rw [vswap_left] at ha
        exact absurd ha hx
      · refine ⟨hay, ?_⟩
        rwa [vswap_of_ne hay hax] at ha
    · rintro ⟨hay, ha⟩
      by_cases hax : a = x
      · subst hax
        exact absurd ha hx
      · refine ⟨hax, ?_⟩
        rwa [vswap_of_ne hay hax]
  | app _ _ ih1 ih2 => simp [ih1, ih2]
  | sub_same x _ _ ih1 ih2 => simp [ih1, ih2]
  | @sub_diff t1 t2 t1' t2' x y _ hxy hx _ ih2 ih1 =>
    have hbody : t1.fv.erase x = t1'.fv.erase y := by
      ext a
      simp only [Finset.mem_erase, ih1, mem_fv_swap_iff]
      constructor
      · rintro ⟨hax, ha⟩
        by_cases hay : a = y
        · subst hay
          rw [vswap_left] at ha
          exact absurd ha hx
        · refine ⟨hay, ?_⟩
          rwa [vswap_of_ne hay hax] at ha
      · rintro ⟨hay, ha⟩
        by_cases hax : a = x
        · subst hax
          exact absurd ha hx
        · refine ⟨hax, ?_⟩
          rwa [vswap_of_ne hay hax]
    simp [fv_sub, hbody, ih2]

/-- Reflexivity of $\alpha$-equivalence. -/
@[refl]
theorem refl (t : Term) : AlphaEq t t := by
  induction t with
  | var x => exact AlphaEq.var x
  | abs x t1 ih => exact AlphaEq.abs_same x ih
  | app t1 t2 ih1 ih2 => exact AlphaEq.app ih1 ih2
  | sub t1 x t2 ih1 ih2 => exact AlphaEq.sub_same x ih1 ih2

/-- Forward stability of $\alpha$-equivalence under atom swapping. -/
theorem swap {t1 t2 : Term} (x y : Atom) (h : AlphaEq t1 t2) :
    AlphaEq (Term.swap x y t1) (Term.swap x y t2) := by
  induction h with
  | var z => exact AlphaEq.var (vswap x y z)
  | abs_same z _ ih => exact AlphaEq.abs_same (vswap x y z) ih
  | @abs_diff u v t1 t2 huv hu _ ih =>
    refine AlphaEq.abs_diff (vswap_neq huv) (notin_fv_nom_equivariance t2 u x y hu) ?_
    rwa [← swap_equivariance]
  | app _ _ ih1 ih2 => exact AlphaEq.app ih1 ih2
  | sub_same z _ _ ih1 ih2 => exact AlphaEq.sub_same (vswap x y z) ih1 ih2
  | @sub_diff t1 t2 t1' t2' u v _ huv hu _ ih2 ih1 =>
    refine AlphaEq.sub_diff ih2 (vswap_neq huv) (notin_fv_nom_equivariance t1' u x y hu) ?_
    rwa [← swap_equivariance]

end AlphaEq

/-- Stability of $\alpha$-equivalence under atom swapping (`aeq_swap`):
$t_1 =_\alpha t_2 \iff (x\ y)\,t_1 =_\alpha (x\ y)\,t_2$. -/
theorem alphaEq_swap_iff (t1 t2 : Term) (x y : Atom) :
    AlphaEq t1 t2 ↔ AlphaEq (Term.swap x y t1) (Term.swap x y t2) := by
  constructor
  · exact AlphaEq.swap x y
  · intro h
    have h' := AlphaEq.swap x y h
    simpa [swap_involutive] using h'

namespace AlphaEq

/-- Symmetry of $\alpha$-equivalence. -/
@[symm]
theorem symm {t1 t2 : Term} (h : AlphaEq t1 t2) : AlphaEq t2 t1 := by
  induction h with
  | var x => exact AlphaEq.var x
  | abs_same x _ ih => exact AlphaEq.abs_same x ih
  | @abs_diff x y t1 t2 hxy hx hbody ih =>
    have hy : y ∉ t1.fv := by
      rw [hbody.fv_eq]
      exact fv_nom_swap x y t2 hx
    refine AlphaEq.abs_diff hxy.symm hy ?_
    have hsw := AlphaEq.swap x y ih
    simpa [swap_symmetric, swap_involutive] using hsw
  | app _ _ ih1 ih2 => exact AlphaEq.app ih1 ih2
  | sub_same x _ _ ih1 ih2 => exact AlphaEq.sub_same x ih1 ih2
  | @sub_diff t1 t2 t1' t2' x y _ hxy hx hbody ih2 ih1 =>
    have hy : y ∉ t1.fv := by
      rw [hbody.fv_eq]
      exact fv_nom_swap x y t1' hx
    refine AlphaEq.sub_diff ih2 hxy.symm hy ?_
    have hsw := AlphaEq.swap x y ih1
    simpa [swap_symmetric, swap_involutive] using hsw

private theorem swap_reduction_aux (t : Term) (x y : Atom) (hx : x ∉ t.fv) (hy : y ∉ t.fv) :
    AlphaEq (Term.swap x y t) t := by
  revert x y
  refine Term.size_induction
    (P := fun t ↦ ∀ x y : Atom, x ∉ t.fv → y ∉ t.fv → AlphaEq (Term.swap x y t) t)
    (fun t ih ↦ ?_) t
  intro x y hx hy
  cases t with
  | var z =>
    simp only [fv_var, Finset.mem_singleton] at hx hy
    simp [swap_var, vswap_of_ne (Ne.symm hx) (Ne.symm hy), AlphaEq.var]
  | abs z t1 =>
    simp only [fv_abs, Finset.mem_erase, not_and_or, not_not] at hx hy
    by_cases hzx : z = x
    · subst hzx
      by_cases hzy : z = y
      · subst hzy
        simpa using AlphaEq.refl (Term.abs z t1)
      · have hy1 : y ∉ t1.fv := hy.resolve_left (Ne.symm hzy)
        simp only [swap_abs, vswap_left]
        exact AlphaEq.abs_diff (Ne.symm hzy) hy1 (AlphaEq.refl _)
    · by_cases hzy : z = y
      · subst hzy
        have hx1 : x ∉ t1.fv := hx.resolve_left (Ne.symm hzx)
        simp only [swap_abs, vswap_right]
        refine AlphaEq.abs_diff (Ne.symm hzx) hx1 ?_
        rw [swap_symmetric]
      · have hx1 : x ∉ t1.fv := hx.resolve_left (Ne.symm hzx)
        have hy1 : y ∉ t1.fv := hy.resolve_left (Ne.symm hzy)
        simp only [swap_abs, vswap_of_ne hzx hzy]
        exact AlphaEq.abs_same z (ih t1 (by simp) x y hx1 hy1)
  | app t1 t2 =>
    simp only [fv_app, Finset.mem_union, not_or] at hx hy
    exact AlphaEq.app
      (ih t1 (by simp only [size_app]; omega) x y hx.1 hy.1)
      (ih t2 (by simp only [size_app]; omega) x y hx.2 hy.2)
  | sub t1 z t2 =>
    simp only [fv_sub, Finset.mem_union, Finset.mem_erase, not_or, not_and_or, not_not] at hx hy
    have ht2 : AlphaEq (Term.swap x y t2) t2 :=
      ih t2 (by simp only [size_sub]; omega) x y hx.2 hy.2
    by_cases hzx : z = x
    · subst hzx
      by_cases hzy : z = y
      · subst hzy
        simpa using AlphaEq.refl (Term.sub t1 z t2)
      · have hy1 : y ∉ t1.fv := hy.1.resolve_left (Ne.symm hzy)
        simp only [swap_sub, vswap_left]
        exact AlphaEq.sub_diff ht2 (Ne.symm hzy) hy1 (AlphaEq.refl _)
    · by_cases hzy : z = y
      · subst hzy
        have hx1 : x ∉ t1.fv := hx.1.resolve_left (Ne.symm hzx)
        simp only [swap_sub, vswap_right]
        refine AlphaEq.sub_diff ht2 (Ne.symm hzx) hx1 ?_
        rw [swap_symmetric]
      · have hx1 : x ∉ t1.fv := hx.1.resolve_left (Ne.symm hzx)
        have hy1 : y ∉ t1.fv := hy.1.resolve_left (Ne.symm hzy)
        simp only [swap_sub, vswap_of_ne hzx hzy]
        exact AlphaEq.sub_same z (ih t1 (by simp only [size_sub]; omega) x y hx1 hy1) ht2

/-- Transitivity of $\alpha$-equivalence. -/
@[trans]
theorem trans {t1 t2 t3 : Term} (h12 : AlphaEq t1 t2) (h23 : AlphaEq t2 t3) : AlphaEq t1 t3 := by
  revert t2 t3
  refine Term.size_induction
    (P := fun t1 ↦ ∀ {t2 t3 : Term}, AlphaEq t1 t2 → AlphaEq t2 t3 → AlphaEq t1 t3)
    (fun t1 ih ↦ ?_) t1
  intro t2 t3 h12 h23
  cases h12 with
  | var x => exact h23
  | @abs_same x u1 u2 hu =>
    cases h23 with
    | abs_same _ hv =>
      exact AlphaEq.abs_same x (ih u1 (by simp) hu hv)
    | @abs_diff _ z _ u3 hxz hx3 hv =>
      exact AlphaEq.abs_diff hxz hx3 (ih u1 (by simp) hu hv)
  | @abs_diff x y u1 u2 hxy hx2 hu =>
    cases h23 with
    | @abs_same _ _ u3 hv =>
      have hx3 : x ∉ u3.fv := by rwa [← hv.fv_eq]
      have hsw : AlphaEq (Term.swap y x u2) (Term.swap y x u3) := AlphaEq.swap y x hv
      exact AlphaEq.abs_diff hxy hx3 (ih u1 (by simp) hu hsw)
    | @abs_diff _ z _ u3 hyz hy3 hv =>
      have hx3 : x ∉ (Term.swap z y u3).fv := by rwa [← hv.fv_eq]
      by_cases hxz : x = z
      · subst hxz
        have hsw : AlphaEq (Term.swap y x u2) (Term.swap y x (Term.swap x y u3)) :=
          AlphaEq.swap y x hv
        rw [swap_symmetric u3 x y, swap_involutive] at hsw
        exact AlphaEq.abs_same x (ih u1 (by simp) hu hsw)
      · have hx3' : x ∉ u3.fv := by
          have h := notin_fv_nom_remove_swap u3 x z y
          rw [vswap_of_ne hxz hxy] at h
          exact h hx3
        have hsw : AlphaEq (Term.swap y x u2) (Term.swap y x (Term.swap z y u3)) :=
          AlphaEq.swap y x hv
        have hred : AlphaEq (Term.swap y x (Term.swap z y u3)) (Term.swap z x u3) := by
          rw [swap_equivariance, vswap_of_ne hyz.symm (Ne.symm hxz), vswap_left]
          exact AlphaEq.swap z x (swap_reduction_aux u3 y x hy3 hx3')
        have hstep1 : AlphaEq u1 (Term.swap y x (Term.swap z y u3)) :=
          ih u1 (by simp) hu hsw
        exact AlphaEq.abs_diff hxz hx3' (ih u1 (by simp) hstep1 hred)
  | @app u1 u2 v1 v2 h1 h2 =>
    cases h23 with
    | app h1' h2' =>
      exact AlphaEq.app
        (ih u1 (by simp only [size_app]; omega) h1 h1')
        (ih u2 (by simp only [size_app]; omega) h2 h2')
  | @sub_same u1 u2 v1 v2 x h1 h2 =>
    cases h23 with
    | sub_same _ h1' h2' =>
      exact AlphaEq.sub_same x
        (ih u1 (by simp only [size_sub]; omega) h1 h1')
        (ih u2 (by simp only [size_sub]; omega) h2 h2')
    | @sub_diff _ _ w1 w2 _ z h2' hxz hx3 h1' =>
      exact AlphaEq.sub_diff
        (ih u2 (by simp only [size_sub]; omega) h2 h2') hxz hx3
        (ih u1 (by simp only [size_sub]; omega) h1 h1')
  | @sub_diff u1 u2 v1 v2 x y h2 hxy hx2 h1 =>
    cases h23 with
    | @sub_same _ _ w1 w2 _ h1' h2' =>
      have hx3 : x ∉ w1.fv := by rwa [← h1'.fv_eq]
      have hsw : AlphaEq (Term.swap y x v1) (Term.swap y x w1) := AlphaEq.swap y x h1'
      exact AlphaEq.sub_diff
        (ih u2 (by simp only [size_sub]; omega) h2 h2') hxy hx3
        (ih u1 (by simp only [size_sub]; omega) h1 hsw)
    | @sub_diff _ _ w1 w2 _ z h2' hyz hy3 h1' =>
      have ht2 : AlphaEq u2 w2 := ih u2 (by simp only [size_sub]; omega) h2 h2'
      have hx3 : x ∉ (Term.swap z y w1).fv := by rwa [← h1'.fv_eq]
      by_cases hxz : x = z
      · subst hxz
        have hsw : AlphaEq (Term.swap y x v1) (Term.swap y x (Term.swap x y w1)) :=
          AlphaEq.swap y x h1'
        rw [swap_symmetric w1 x y, swap_involutive] at hsw
        exact AlphaEq.sub_same x (ih u1 (by simp only [size_sub]; omega) h1 hsw) ht2
      · have hx3' : x ∉ w1.fv := by
          have h := notin_fv_nom_remove_swap w1 x z y
          rw [vswap_of_ne hxz hxy] at h
          exact h hx3
        have hsw : AlphaEq (Term.swap y x v1) (Term.swap y x (Term.swap z y w1)) :=
          AlphaEq.swap y x h1'
        have hred : AlphaEq (Term.swap y x (Term.swap z y w1)) (Term.swap z x w1) := by
          rw [swap_equivariance, vswap_of_ne hyz.symm (Ne.symm hxz), vswap_left]
          exact AlphaEq.swap z x (swap_reduction_aux w1 y x hy3 hx3')
        have hstep1 : AlphaEq u1 (Term.swap y x (Term.swap z y w1)) :=
          ih u1 (by simp only [size_sub]; omega) h1 hsw
        exact AlphaEq.sub_diff ht2 hxz hx3' (ih u1 (by simp only [size_sub]; omega) hstep1 hred)

end AlphaEq

/-- $\alpha$-equivalence is an equivalence relation on nominal $\lambda$-terms with explicit
substitutions. -/
theorem equivalence_alphaEq : Equivalence AlphaEq :=
  ⟨AlphaEq.refl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

namespace Term

/-- Swapping two variables not free in `t` yields a term $\alpha$-equivalent to `t`
(`swap_reduction`). -/
theorem swap_reduction (t : Term) (x y : Atom) (hx : x ∉ t.fv) (hy : y ∉ t.fv) :
    AlphaEq (swap x y t) t :=
  AlphaEq.swap_reduction_aux t x y hx hy

/-- Merging two swaps sharing a common non-free variable (`aeq_swap_swap`):
if $z \notin \mathrm{fv}(t)$ and $x \notin \mathrm{fv}(t)$, then
$(z\ x)((x\ y)\,t) =_\alpha (z\ y)\,t$. -/
theorem aeq_swap_swap (t : Term) (x y z : Atom) (hz : z ∉ t.fv) (hx : x ∉ t.fv) :
    AlphaEq (swap z x (swap x y t)) (swap z y t) := by
  by_cases hzy : z = y
  · subst hzy
    rw [swap_id, swap_symmetric t x z, swap_involutive]
  · by_cases hxy : x = y
    · subst hxy
      rw [swap_id]
    · rw [shuffle_swap t hzy hxy]
      exact AlphaEq.swap z y (swap_reduction t z x hz hx)

end Term

end Papers.arxiv_2309_13801
