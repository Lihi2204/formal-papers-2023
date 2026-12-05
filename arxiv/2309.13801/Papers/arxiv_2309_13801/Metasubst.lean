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

public import Papers.arxiv_2309_13801.AlphaEq

/-!
# Metasubstitution and the Substitution Lemma for Nominal $\lambda$-Terms

This module formalizes capture-avoiding metasubstitution `Papers.arxiv_2309_13801.Term.msubst` on
nominal $\lambda$-terms extended with a generic explicit substitution operator, proves its stability
under $\alpha$-equivalence, its equivariance under atom swapping, its binder-propagation equations,
and the full Substitution Lemma, following Section 3 of Maria J. D. Lima and Flávio L. C. de Moura,
*A Formalized Extension of the Substitution Lemma in Coq* (`arXiv:2309.13801`).

Unlike the original Coq presentation, which postulated `Eq_implies_equality` as an axiom to rewrite
free-variable sets inside `atom_fresh` calls, every result here is proved strictly in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) because `Finset Atom` enjoys
extensional equality (`Papers.arxiv_2309_13801.AlphaEq.fv_eq`).

## Main declarations

- `Papers.arxiv_2309_13801.Term.msubst`: capture-avoiding metasubstitution $\{x := u\}\,t$ defined
  by well-founded recursion on `Term.size` (`subst_rec_fun`).
- `Papers.arxiv_2309_13801.Term.msubst_var`, `Papers.arxiv_2309_13801.Term.msubst_app`,
  `Papers.arxiv_2309_13801.Term.msubst_abs_eq`, `Papers.arxiv_2309_13801.Term.msubst_sub_eq`:
  definitional reduction rules (`m_subst_abs_eq`, `m_subst_sub_eq`).
- `Papers.arxiv_2309_13801.Term.msubst_notin`: if $x \notin \mathrm{fv}(t)$ then
  $\{x := u\}\,t =_\alpha t$ (`m_subst_notin`).
- `Papers.arxiv_2309_13801.Term.fv_msubst_subset`, `Papers.arxiv_2309_13801.Term.notin_fv_msubst`:
  free-variable bounds for metasubstitution.
- `Papers.arxiv_2309_13801.Term.aeq_msubst_in`: stability of metasubstitution in the substituted
  argument (`aeq_m_subst_in`).
- `Papers.arxiv_2309_13801.Term.aeq_msubst_out`: stability of metasubstitution in the target body
  (`aeq_m_subst_out`).
- `Papers.arxiv_2309_13801.Term.aeq_msubst_eq`: full $\alpha$-congruence of metasubstitution
  (`aeq_m_subst_eq`).
- `Papers.arxiv_2309_13801.Term.swap_msubst`: equivariance of metasubstitution under swapping
  (`swap_subst_rec_fun`, `swap_m_subst`).
- `Papers.arxiv_2309_13801.Term.msubst_abs_neq`, `Papers.arxiv_2309_13801.Term.msubst_sub_neq`:
  binder propagation for metasubstitution with any fresh variable (`m_subst_abs_neq`,
  `m_subst_sub_neq`).
- `Papers.arxiv_2309_13801.Term.msubst_lemma`: the Substitution Lemma for nominal $\lambda$-terms
  with explicit substitutions (`m_subst_lemma`).

## Source correspondence

Corresponds to Section 3 of `mourafrom2023.tex` (`lines 414–657`):
- `subst_rec_fun` (`lines 460–476`, `\label{msubst}`): `Papers.arxiv_2309_13801.Term.msubst`
- `m_subst_notin` (`line 490`): `Papers.arxiv_2309_13801.Term.msubst_notin`
- `m_subst_abs_eq` (`line 509`): `Papers.arxiv_2309_13801.Term.msubst_abs_eq`
- `m_subst_sub_eq` (`line 512`): `Papers.arxiv_2309_13801.Term.msubst_sub_eq`
- `aeq_m_subst_in_trial` (`line 520`), `aeq_m_subst_in` (`line 543`):
  `Papers.arxiv_2309_13801.Term.aeq_msubst_in`
- `aeq_m_subst_out` (`line 573`): `Papers.arxiv_2309_13801.Term.aeq_msubst_out`
- `aeq_m_subst_eq` (`line 595`): `Papers.arxiv_2309_13801.Term.aeq_msubst_eq`
- `swap_m_subst` (`line 525`), `swap_subst_rec_fun` (`line 602`):
  `Papers.arxiv_2309_13801.Term.swap_msubst`
- `m_subst_abs_neq` (`line 619`): `Papers.arxiv_2309_13801.Term.msubst_abs_neq`
- `m_subst_sub_neq` (`line 622`): `Papers.arxiv_2309_13801.Term.msubst_sub_neq`
- `m_subst_lemma` (`lines 632–634`): `Papers.arxiv_2309_13801.Term.msubst_lemma`
-/

@[expose] public section

namespace Papers.arxiv_2309_13801

namespace Term

/-- Capture-avoiding metasubstitution $\{x := u\}\,t$ on nominal $\lambda$-terms with explicit
substitutions (`subst_rec_fun`), defined by well-founded recursion on `t.size`. Whenever
propagated beneath an abstraction or explicit substitution binder $y \neq x$, the binder is
renamed to a fresh atom outside $\mathrm{fv}(u) \cup \mathrm{fv}(t) \cup \{x\}$. -/
def msubst (t u : Term) (x : Atom) : Term :=
  match t with
  | var y => if x = y then u else var y
  | abs y t1 =>
    if x = y then
      abs y t1
    else
      let z := freshAtom (u.fv ∪ (abs y t1).fv ∪ {x})
      abs z (msubst (swap y z t1) u x)
  | app t1 t2 => app (msubst t1 u x) (msubst t2 u x)
  | sub t1 y t2 =>
    if x = y then
      sub t1 y (msubst t2 u x)
    else
      let z := freshAtom (u.fv ∪ (sub t1 y t2).fv ∪ {x})
      sub (msubst (swap y z t1) u x) z (msubst t2 u x)
termination_by t.size
decreasing_by
  all_goals simp only [swap_size_eq, size_abs, size_app, size_sub]; omega

@[simp, grind =]
lemma msubst_var (y : Atom) (u : Term) (x : Atom) :
    msubst (var y) u x = if x = y then u else var y := by
  rw [msubst]

@[simp, grind =]
lemma msubst_app (t1 t2 u : Term) (x : Atom) :
    msubst (app t1 t2) u x = app (msubst t1 u x) (msubst t2 u x) := by
  rw [msubst]

/-- Metasubstitution into an abstraction with the same bound variable is a no-op
(`m_subst_abs_eq`). -/
@[simp, grind =]
theorem msubst_abs_eq (u : Term) (x : Atom) (t : Term) :
    msubst (abs x t) u x = abs x t := by
  rw [msubst]
  simp

/-- Unfolding of metasubstitution into an abstraction with a distinct bound variable. -/
lemma msubst_abs_of_ne {x y : Atom} (hxy : x ≠ y) (t u : Term) :
    msubst (abs y t) u x =
      let z := freshAtom (u.fv ∪ (abs y t).fv ∪ {x})
      abs z (msubst (swap y z t) u x) := by
  rw [msubst]
  simp [hxy]

/-- Metasubstitution into an explicit substitution with the same bound variable only acts on the
substituted subterm (`m_subst_sub_eq`). -/
@[simp, grind =]
theorem msubst_sub_eq (u : Term) (x : Atom) (t1 t2 : Term) :
    msubst (sub t1 x t2) u x = sub t1 x (msubst t2 u x) := by
  rw [msubst]
  simp

/-- Unfolding of metasubstitution into an explicit substitution with a distinct bound variable. -/
lemma msubst_sub_of_ne {x y : Atom} (hxy : x ≠ y) (t1 t2 u : Term) :
    msubst (sub t1 y t2) u x =
      let z := freshAtom (u.fv ∪ (sub t1 y t2).fv ∪ {x})
      sub (msubst (swap y z t1) u x) z (msubst t2 u x) := by
  rw [msubst]
  simp [hxy]

/-- If $x \notin \mathrm{fv}(t)$, then $\{x := u\}\,t =_\alpha t$ (`m_subst_notin`). -/
theorem msubst_notin (t u : Term) (x : Atom) (hx : x ∉ t.fv) :
    AlphaEq (msubst t u x) t := by
  revert u x
  refine Term.size_induction
    (P := fun t ↦ ∀ (u : Term) (x : Atom), x ∉ t.fv → AlphaEq (msubst t u x) t)
    (fun t ih ↦ ?_) t
  intro u x hx
  cases t with
  | var y =>
    simp only [fv_var, Finset.mem_singleton] at hx
    simp [msubst_var, hx, AlphaEq.var]
  | abs y t1 =>
    by_cases hxy : x = y
    · subst hxy
      rw [msubst_abs_eq]
    · rw [msubst_abs_of_ne hxy]
      dsimp only
      let z := freshAtom (u.fv ∪ (abs y t1).fv ∪ {x})
      have hz : z ∉ u.fv ∪ (abs y t1).fv ∪ {x} := freshAtom_not_mem _
      simp only [Finset.mem_union, Finset.mem_singleton, fv_abs, Finset.mem_erase,
        not_or, not_and_or, not_not] at hz hx
      have hx1 : x ∉ t1.fv := hx.resolve_left hxy
      have hxz : z ≠ x := hz.2
      have hxsw : x ∉ (swap y z t1).fv := by
        have := notin_fv_nom_equivariance t1 x y z hx1
        rwa [vswap_of_ne hxy hxz.symm] at this
      have ih_body : AlphaEq (msubst (swap y z t1) u x) (swap y z t1) :=
        ih (swap y z t1) (by simp) u x hxsw
      by_cases hzy : z = y
      · change AlphaEq (abs z (msubst (swap y z t1) u x)) (abs y t1)
        rw [hzy] at ih_body ⊢
        exact AlphaEq.abs_same y (by simpa [swap_id] using ih_body)
      · have hz1 : z ∉ t1.fv := hz.1.2.resolve_left hzy
        exact AlphaEq.abs_diff hzy hz1 ih_body
  | app t1 t2 =>
    simp only [fv_app, Finset.mem_union, not_or] at hx
    rw [msubst_app]
    exact AlphaEq.app
      (ih t1 (by simp only [size_app]; omega) u x hx.1)
      (ih t2 (by simp only [size_app]; omega) u x hx.2)
  | sub t1 y t2 =>
    simp only [fv_sub, Finset.mem_union, Finset.mem_erase, not_or, not_and_or, not_not] at hx
    have iht2 : AlphaEq (msubst t2 u x) t2 :=
      ih t2 (by simp only [size_sub]; omega) u x hx.2
    by_cases hxy : x = y
    · subst hxy
      rw [msubst_sub_eq]
      exact AlphaEq.sub_same x (AlphaEq.refl t1) iht2
    · rw [msubst_sub_of_ne hxy]
      dsimp only
      let z := freshAtom (u.fv ∪ (sub t1 y t2).fv ∪ {x})
      have hz : z ∉ u.fv ∪ (sub t1 y t2).fv ∪ {x} := freshAtom_not_mem _
      simp only [Finset.mem_union, Finset.mem_singleton, fv_sub, Finset.mem_erase,
        not_or, not_and_or, not_not] at hz
      have hx1 : x ∉ t1.fv := hx.1.resolve_left hxy
      have hxz : z ≠ x := hz.2
      have hxsw : x ∉ (swap y z t1).fv := by
        have := notin_fv_nom_equivariance t1 x y z hx1
        rwa [vswap_of_ne hxy hxz.symm] at this
      have ih_body : AlphaEq (msubst (swap y z t1) u x) (swap y z t1) :=
        ih (swap y z t1) (by simp only [swap_size_eq, size_sub]; omega) u x hxsw
      by_cases hzy : z = y
      · change AlphaEq (sub (msubst (swap y z t1) u x) z (msubst t2 u x)) (sub t1 y t2)
        rw [hzy] at ih_body ⊢
        exact AlphaEq.sub_same y (by simpa [swap_id] using ih_body) iht2
      · have hz1 : z ∉ t1.fv := hz.1.2.1.resolve_left hzy
        exact AlphaEq.sub_diff iht2 hzy hz1 ih_body

/-- Upper bound on the free variables of a metasubstitution:
$\mathrm{fv}(\{x := u\}\,t) \subseteq (\mathrm{fv}(t) \setminus \{x\}) \cup \mathrm{fv}(u)$. -/
lemma fv_msubst_subset (t u : Term) (x : Atom) :
    (msubst t u x).fv ⊆ t.fv.erase x ∪ u.fv := by
  revert u x
  refine Term.size_induction
    (P := fun t ↦ ∀ (u : Term) (x : Atom), (msubst t u x).fv ⊆ t.fv.erase x ∪ u.fv)
    (fun t ih ↦ ?_) t
  intro u x a ha
  cases t with
  | var y =>
    rw [msubst_var] at ha
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte] at ha
      exact Finset.mem_union_right _ ha
    · simp only [hxy, ↓reduceIte, fv_var, Finset.mem_singleton] at ha
      subst ha
      exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_singleton_self _⟩)
  | abs y t1 =>
    by_cases hxy : x = y
    · subst hxy
      rw [msubst_abs_eq] at ha
      simp only [fv_abs, Finset.mem_erase] at ha
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ha.1, Finset.mem_erase.mpr ha⟩)
    · rw [msubst_abs_of_ne hxy] at ha
      dsimp only at ha
      let z := freshAtom (u.fv ∪ (abs y t1).fv ∪ {x})
      have hz : z ∉ u.fv ∪ (abs y t1).fv ∪ {x} := freshAtom_not_mem _
      simp only [Finset.mem_union, Finset.mem_singleton, fv_abs, Finset.mem_erase,
        not_or, not_and_or, not_not] at hz
      simp only [fv_abs, Finset.mem_erase] at ha
      have hsub := ih (swap y z t1) (by simp) u x ha.2
      simp only [Finset.mem_union, Finset.mem_erase, mem_fv_swap_iff] at hsub
      rcases hsub with ⟨hax, hsw⟩ | hau
      · refine Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hax, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩)
        · by_cases hay : a = y
          · subst hay
            rw [vswap_left] at hsw
            rcases hz.1.2 with hzy | hz1
            · exact absurd hzy (Ne.symm ha.1)
            · exact absurd hsw hz1
          · exact hay
        · by_cases hay : a = y
          · subst hay
            rw [vswap_left] at hsw
            rcases hz.1.2 with hzy | hz1
            · exact absurd hzy (Ne.symm ha.1)
            · exact absurd hsw hz1
          · have haz_z : a ≠ z := ha.1
            rwa [vswap_of_ne hay haz_z] at hsw
      · exact Finset.mem_union_right _ hau
  | app t1 t2 =>
    rw [msubst_app, fv_app, Finset.mem_union] at ha
    rcases ha with ha1 | ha2
    · have h1 := ih t1 (by simp only [size_app]; omega) u x ha1
      simp only [Finset.mem_union, Finset.mem_erase, fv_app] at h1 ⊢
      rcases h1 with ⟨hax, ht1⟩ | hau
      · exact Or.inl ⟨hax, Or.inl ht1⟩
      · exact Or.inr hau
    · have h2 := ih t2 (by simp only [size_app]; omega) u x ha2
      simp only [Finset.mem_union, Finset.mem_erase, fv_app] at h2 ⊢
      rcases h2 with ⟨hax, ht2⟩ | hau
      · exact Or.inl ⟨hax, Or.inr ht2⟩
      · exact Or.inr hau
  | sub t1 y t2 =>
    by_cases hxy : x = y
    · subst hxy
      rw [msubst_sub_eq, fv_sub, Finset.mem_union] at ha
      rcases ha with ha1 | ha2
      · simp only [Finset.mem_erase] at ha1
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨ha1.1, Finset.mem_union_left _ (Finset.mem_erase.mpr ha1)⟩)
      · have h2 := ih t2 (by simp only [size_sub]; omega) u x ha2
        simp only [Finset.mem_union, Finset.mem_erase, fv_sub] at h2 ⊢
        rcases h2 with ⟨hax, ht2⟩ | hau
        · exact Or.inl ⟨hax, Or.inr ht2⟩
        · exact Or.inr hau
    · rw [msubst_sub_of_ne hxy] at ha
      dsimp only at ha
      let z := freshAtom (u.fv ∪ (sub t1 y t2).fv ∪ {x})
      have hz : z ∉ u.fv ∪ (sub t1 y t2).fv ∪ {x} := freshAtom_not_mem _
      simp only [Finset.mem_union, Finset.mem_singleton, fv_sub, Finset.mem_erase,
        not_or, not_and_or, not_not] at hz
      simp only [fv_sub, Finset.mem_union, Finset.mem_erase] at ha
      rcases ha with ⟨haz, ha1⟩ | ha2
      · have hsub := ih (swap y z t1) (by simp only [swap_size_eq, size_sub]; omega) u x ha1
        simp only [Finset.mem_union, Finset.mem_erase, mem_fv_swap_iff] at hsub
        rcases hsub with ⟨hax, hsw⟩ | hau
        · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hax, Finset.mem_union_left _ ?_⟩)
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · by_cases hay : a = y
            · subst hay
              rw [vswap_left] at hsw
              rcases hz.1.2.1 with hzy | hz1
              · exact absurd hzy (Ne.symm haz)
              · exact absurd hsw hz1
            · exact hay
          · by_cases hay : a = y
            · subst hay
              rw [vswap_left] at hsw
              rcases hz.1.2.1 with hzy | hz1
              · exact absurd hzy (Ne.symm haz)
              · exact absurd hsw hz1
            · have haz_z : a ≠ z := haz
              rwa [vswap_of_ne hay haz_z] at hsw
        · exact Finset.mem_union_right _ hau
      · have h2 := ih t2 (by simp only [size_sub]; omega) u x ha2
        simp only [Finset.mem_union, Finset.mem_erase, fv_sub] at h2 ⊢
        rcases h2 with ⟨hax, ht2⟩ | hau
        · exact Or.inl ⟨hax, Or.inr ht2⟩
        · exact Or.inr hau

/-- Freshness preservation for metasubstitution: if $a \notin \mathrm{fv}(u)$ and either $a = x$
or $a \notin \mathrm{fv}(t)$, then $a \notin \mathrm{fv}(\{x := u\}\,t)$. -/
lemma notin_fv_msubst {t u : Term} {x a : Atom}
    (hau : a ∉ u.fv) (hat : a = x ∨ a ∉ t.fv) :
    a ∉ (msubst t u x).fv := by
  intro ha
  have hsub := fv_msubst_subset t u x ha
  simp only [Finset.mem_union, Finset.mem_erase] at hsub
  rcases hsub with ⟨hax, ht⟩ | hu
  · rcases hat with rfl | hnt
    · exact hax rfl
    · exact hnt ht
  · exact hau hu

/-- Stability of metasubstitution in the substituted argument (`aeq_m_subst_in`).
Because `AlphaEq.fv_eq` gives propositional equality `u.fv = u'.fv`, both sides choose the exact
same fresh atom in the abstraction and explicit substitution cases without needing any extra
axiom. -/
theorem aeq_msubst_in (t u u' : Term) (x : Atom) (hu : AlphaEq u u') :
    AlphaEq (msubst t u x) (msubst t u' x) := by
  revert u u' x
  refine Term.size_induction
    (P := fun t ↦ ∀ (u u' : Term) (x : Atom), AlphaEq u u' →
      AlphaEq (msubst t u x) (msubst t u' x))
    (fun t ih ↦ ?_) t
  intro u u' x hu
  cases t with
  | var y =>
    simp only [msubst_var]
    split_ifs
    · exact hu
    · exact AlphaEq.var y
  | abs y t1 =>
    by_cases hxy : x = y
    · subst hxy
      simp only [msubst_abs_eq]
      exact AlphaEq.refl _
    · rw [msubst_abs_of_ne hxy, msubst_abs_of_ne hxy]
      dsimp only
      have hfv : u.fv = u'.fv := hu.fv_eq
      rw [hfv]
      exact AlphaEq.abs_same _ (ih (swap y _ t1) (by simp) u u' x hu)
  | app t1 t2 =>
    simp only [msubst_app]
    exact AlphaEq.app
      (ih t1 (by simp only [size_app]; omega) u u' x hu)
      (ih t2 (by simp only [size_app]; omega) u u' x hu)
  | sub t1 y t2 =>
    by_cases hxy : x = y
    · subst hxy
      simp only [msubst_sub_eq]
      exact AlphaEq.sub_same x (AlphaEq.refl t1)
        (ih t2 (by simp only [size_sub]; omega) u u' x hu)
    · rw [msubst_sub_of_ne hxy, msubst_sub_of_ne hxy]
      dsimp only
      have hfv : u.fv = u'.fv := hu.fv_eq
      rw [hfv]
      exact AlphaEq.sub_same _
        (ih (swap y _ t1) (by simp only [swap_size_eq, size_sub]; omega) u u' x hu)
        (ih t2 (by simp only [size_sub]; omega) u u' x hu)

private lemma aeq_binder_diff_left {x y y0 : Atom} {t1 t2 : Term}
    (hyy0 : y ≠ y0) (hy2 : y ∉ t2.fv) (hbody : AlphaEq t1 (swap y0 y t2))
    (hxy : x = y) {z : Atom} (hzx : z ≠ x) (hz2 : z = y0 ∨ z ∉ t2.fv) :
    x ∉ (swap y0 z t2).fv ∧
      AlphaEq (abs x t1) (abs z (swap y0 z t2)) := by
  subst hxy
  have hxsw : x ∉ (swap y0 z t2).fv := by
    have := notin_fv_nom_equivariance t2 x y0 z hy2
    rwa [vswap_of_ne hyy0 hzx.symm] at this
  refine ⟨hxsw, ?_⟩
  by_cases hzy0 : z = y0
  · rw [hzy0, swap_id]
    exact AlphaEq.abs_diff hyy0 hy2 hbody
  · have hzt2 : z ∉ t2.fv := hz2.resolve_left hzy0
    refine AlphaEq.abs_diff hzx.symm hxsw ?_
    have hmerge : AlphaEq (swap z x (swap y0 z t2)) (swap y0 x t2) := by
      rw [swap_symmetric t2 y0 z]
      have h := aeq_swap_swap t2 z y0 x hy2 hzt2
      rw [swap_symmetric t2 x y0] at h
      rwa [swap_symmetric _ x z] at h
    exact hbody.trans hmerge.symm

private lemma aeq_binder_diff_body_swap {y y0 z : Atom} {t1 t2 : Term}
    (hy2 : y ∉ t2.fv) (hbody : AlphaEq t1 (swap y0 y t2)) (hz2 : z = y0 ∨ z ∉ t2.fv) :
    AlphaEq (swap y z t1) (swap y0 z t2) := by
  by_cases hzy0 : z = y0
  · rw [hzy0, swap_id]
    have h1 := AlphaEq.swap y y0 hbody
    simpa [swap_symmetric t2 y0 y, swap_involutive] using h1
  · have hzt2 : z ∉ t2.fv := hz2.resolve_left hzy0
    have h1 : AlphaEq (swap y z t1) (swap y z (swap y0 y t2)) := AlphaEq.swap y z hbody
    have h2 : AlphaEq (swap z y (swap y y0 t2)) (swap z y0 t2) :=
      aeq_swap_swap t2 y y0 z hzt2 hy2
    rw [swap_symmetric _ z y, swap_symmetric t2 y y0, swap_symmetric t2 z y0] at h2
    exact h1.trans h2

private lemma aeq_binder_diff_right {y z : Atom} {t1 : Term}
    (hz1 : z = y ∨ z ∉ t1.fv) :
    AlphaEq (abs z (swap y z t1)) (abs y t1) := by
  by_cases hzy : z = y
  · rw [hzy, swap_id]
  · exact AlphaEq.abs_diff hzy (hz1.resolve_left hzy) (AlphaEq.refl _)

private lemma aeq_msubst_out_abs_diff {y y0 x : Atom} {t1 t2 u : Term}
    (ih : ∀ (t' : Term), t'.size < (abs y t1).size → ∀ (t'' u' : Term) (x' : Atom),
      AlphaEq t' t'' → AlphaEq (msubst t' u' x') (msubst t'' u' x'))
    (hyy0 : y ≠ y0) (hy2 : y ∉ t2.fv) (hbody : AlphaEq t1 (swap y0 y t2)) :
    AlphaEq (msubst (abs y t1) u x) (msubst (abs y0 t2) u x) := by
  have hfv_abs : (abs y t1).fv = (abs y0 t2).fv :=
    (AlphaEq.abs_diff hyy0 hy2 hbody).fv_eq
  by_cases hxy : x = y
  · subst hxy
    rw [msubst_abs_eq, msubst_abs_of_ne hyy0]
    dsimp only
    let z := freshAtom (u.fv ∪ (abs y0 t2).fv ∪ {x})
    have hz : z ∉ u.fv ∪ (abs y0 t2).fv ∪ {x} := freshAtom_not_mem _
    simp only [Finset.mem_union, Finset.mem_singleton, fv_abs, Finset.mem_erase,
      not_or, not_and_or, not_not] at hz
    obtain ⟨hxsw, hstep⟩ := aeq_binder_diff_left hyy0 hy2 hbody rfl hz.2 hz.1.2
    exact hstep.trans (AlphaEq.abs_same z (msubst_notin (swap y0 z t2) u x hxsw).symm)
  · by_cases hxy0 : x = y0
    · subst hxy0
      rw [msubst_abs_of_ne hxy, msubst_abs_eq]
      dsimp only
      let z := freshAtom (u.fv ∪ (abs y t1).fv ∪ {x})
      have hz : z ∉ u.fv ∪ (abs y t1).fv ∪ {x} := freshAtom_not_mem _
      simp only [Finset.mem_union, Finset.mem_singleton, fv_abs, Finset.mem_erase,
        not_or, not_and_or, not_not] at hz
      have hx1 : x ∉ t1.fv := by rw [hbody.fv_eq]; exact fv_nom_swap y x t2 hy2
      have hxsw : x ∉ (swap y z t1).fv := by
        have := notin_fv_nom_equivariance t1 x y z hx1
        rwa [vswap_of_ne hxy (Ne.symm hz.2)] at this
      have hnoop := msubst_notin (swap y z t1) u x hxsw
      exact (AlphaEq.abs_same z hnoop).trans
        ((aeq_binder_diff_right hz.1.2).trans (AlphaEq.abs_diff (Ne.symm hxy) hy2 hbody))
    · rw [msubst_abs_of_ne hxy, msubst_abs_of_ne hxy0]
      dsimp only
      rw [hfv_abs]
      let z := freshAtom (u.fv ∪ (abs y0 t2).fv ∪ {x})
      have hz : z ∉ u.fv ∪ (abs y0 t2).fv ∪ {x} := freshAtom_not_mem _
      simp only [Finset.mem_union, Finset.mem_singleton, fv_abs, Finset.mem_erase,
        not_or, not_and_or, not_not] at hz
      exact AlphaEq.abs_same z
        (ih (swap y z t1) (by simp) (swap y0 z t2) u x
          (aeq_binder_diff_body_swap hy2 hbody hz.1.2))

private lemma aeq_msubst_out_sub_diff {y y0 x : Atom} {t1 t2 t1' t2' u : Term}
    (ih1 : ∀ (t' : Term), t'.size = t1.size → ∀ (t'' u' : Term) (x' : Atom),
      AlphaEq t' t'' → AlphaEq (msubst t' u' x') (msubst t'' u' x'))
    (ht2 : AlphaEq (msubst t2 u x) (msubst t2' u x))
    (h2 : AlphaEq t2 t2') (hyy0 : y ≠ y0) (hy1' : y ∉ t1'.fv) (h1 : AlphaEq t1 (swap y0 y t1')) :
    AlphaEq (msubst (sub t1 y t2) u x) (msubst (sub t1' y0 t2') u x) := by
  have hfv_sub : (sub t1 y t2).fv = (sub t1' y0 t2').fv :=
    (AlphaEq.sub_diff h2 hyy0 hy1' h1).fv_eq
  by_cases hxy : x = y
  · subst hxy
    rw [msubst_sub_eq, msubst_sub_of_ne hyy0]
    dsimp only
    let z := freshAtom (u.fv ∪ (sub t1' y0 t2').fv ∪ {x})
    have hz : z ∉ u.fv ∪ (sub t1' y0 t2').fv ∪ {x} := freshAtom_not_mem _
    simp only [Finset.mem_union, Finset.mem_singleton, fv_sub, Finset.mem_erase,
      not_or, not_and_or, not_not] at hz
    have hxsw : x ∉ (swap y0 z t1').fv := by
      have := notin_fv_nom_equivariance t1' x y0 z hy1'
      rwa [vswap_of_ne hyy0 (Ne.symm hz.2)] at this
    have hnoop := msubst_notin (swap y0 z t1') u x hxsw
    have hstep : AlphaEq (sub t1 x (msubst t2 u x))
        (sub (swap y0 z t1') z (msubst t2' u x)) := by
      by_cases hzy0 : z = y0
      · rw [hzy0, swap_id]; exact AlphaEq.sub_diff ht2 hyy0 hy1' h1
      · have hz1' : z ∉ t1'.fv := hz.1.2.1.resolve_left hzy0
        refine AlphaEq.sub_diff ht2 (Ne.symm hz.2) hxsw ?_
        have hmerge : AlphaEq (swap z x (swap y0 z t1')) (swap y0 x t1') := by
          rw [swap_symmetric t1' y0 z]
          have h := aeq_swap_swap t1' z y0 x hy1' hz1'
          rw [swap_symmetric t1' x y0] at h
          rwa [swap_symmetric _ x z] at h
        exact h1.trans hmerge.symm
    exact hstep.trans (AlphaEq.sub_same z hnoop.symm (AlphaEq.refl _))
  · by_cases hxy0 : x = y0
    · subst hxy0
      rw [msubst_sub_of_ne hxy, msubst_sub_eq]
      dsimp only
      let z := freshAtom (u.fv ∪ (sub t1 y t2).fv ∪ {x})
      have hz : z ∉ u.fv ∪ (sub t1 y t2).fv ∪ {x} := freshAtom_not_mem _
      simp only [Finset.mem_union, Finset.mem_singleton, fv_sub, Finset.mem_erase,
        not_or, not_and_or, not_not] at hz
      have hx1 : x ∉ t1.fv := by rw [h1.fv_eq]; exact fv_nom_swap y x t1' hy1'
      have hxsw : x ∉ (swap y z t1).fv := by
        have := notin_fv_nom_equivariance t1 x y z hx1
        rwa [vswap_of_ne hxy (Ne.symm hz.2)] at this
      have hnoop := msubst_notin (swap y z t1) u x hxsw
      have hstep : AlphaEq (sub (swap y z t1) z (msubst t2 u x)) (sub t1 y (msubst t2 u x)) := by
        by_cases hzy : z = y
        · rw [hzy, swap_id]
        · exact AlphaEq.sub_diff (AlphaEq.refl _) hzy (hz.1.2.1.resolve_left hzy) (AlphaEq.refl _)
      exact (AlphaEq.sub_same z hnoop (AlphaEq.refl _)).trans
        (hstep.trans (AlphaEq.sub_diff ht2 (Ne.symm hxy) hy1' h1))
    · rw [msubst_sub_of_ne hxy, msubst_sub_of_ne hxy0]
      dsimp only
      rw [hfv_sub]
      let z := freshAtom (u.fv ∪ (sub t1' y0 t2').fv ∪ {x})
      have hz : z ∉ u.fv ∪ (sub t1' y0 t2').fv ∪ {x} := freshAtom_not_mem _
      simp only [Finset.mem_union, Finset.mem_singleton, fv_sub, Finset.mem_erase,
        not_or, not_and_or, not_not] at hz
      exact AlphaEq.sub_same z
        (ih1 (swap y z t1) (swap_size_eq y z t1) (swap y0 z t1') u x
          (aeq_binder_diff_body_swap hy1' h1 hz.1.2.1))
        ht2

/-- Stability of metasubstitution in the target body (`aeq_m_subst_out`). -/
theorem aeq_msubst_out (t t' u : Term) (x : Atom) (ht : AlphaEq t t') :
    AlphaEq (msubst t u x) (msubst t' u x) := by
  revert t' u x
  refine Term.size_induction
    (P := fun t ↦ ∀ (t' u : Term) (x : Atom), AlphaEq t t' →
      AlphaEq (msubst t u x) (msubst t' u x))
    (fun t ih ↦ ?_) t
  intro t' u x ht
  cases ht with
  | var y => exact AlphaEq.refl _
  | @abs_same y t1 t2 hbody =>
    by_cases hxy : x = y
    · subst hxy
      simp only [msubst_abs_eq]
      exact AlphaEq.abs_same x hbody
    · rw [msubst_abs_of_ne hxy, msubst_abs_of_ne hxy]
      dsimp only
      have hfv : (abs y t1).fv = (abs y t2).fv := (AlphaEq.abs_same y hbody).fv_eq
      rw [hfv]
      let z := freshAtom (u.fv ∪ (abs y t2).fv ∪ {x})
      exact AlphaEq.abs_same z
        (ih (swap y z t1) (by simp) (swap y z t2) u x (AlphaEq.swap y z hbody))
  | @abs_diff y y0 t1 t2 hyy0 hy2 hbody =>
    exact aeq_msubst_out_abs_diff ih hyy0 hy2 hbody
  | @app t1 t2 t1' t2' h1 h2 =>
    simp only [msubst_app]
    exact AlphaEq.app
      (ih t1 (by simp only [size_app]; omega) t1' u x h1)
      (ih t2 (by simp only [size_app]; omega) t2' u x h2)
  | @sub_same t1 t2 t1' t2' y h1 h2 =>
    have iht2 := ih t2 (by simp only [size_sub]; omega) t2' u x h2
    by_cases hxy : x = y
    · subst hxy
      simp only [msubst_sub_eq]
      exact AlphaEq.sub_same x h1 iht2
    · rw [msubst_sub_of_ne hxy, msubst_sub_of_ne hxy]
      dsimp only
      have hfv : (sub t1 y t2).fv = (sub t1' y t2').fv := (AlphaEq.sub_same y h1 h2).fv_eq
      rw [hfv]
      let z := freshAtom (u.fv ∪ (sub t1' y t2').fv ∪ {x})
      exact AlphaEq.sub_same z
        (ih (swap y z t1) (by simp only [swap_size_eq, size_sub]; omega)
          (swap y z t1') u x (AlphaEq.swap y z h1))
        iht2
  | @sub_diff t1 t2 t1' t2' y y0 h2 hyy0 hy1' h1 =>
    exact aeq_msubst_out_sub_diff
      (fun t' hsz ↦ ih t' (by simp only [size_sub, hsz]; omega))
      (ih t2 (by simp only [size_sub]; omega) t2' u x h2) h2 hyy0 hy1' h1

/-- Full $\alpha$-congruence of metasubstitution (`aeq_m_subst_eq`):
if $t =_\alpha t'$ and $u =_\alpha u'$, then $\{x := u\}\,t =_\alpha \{x := u'\}\,t'$. -/
theorem aeq_msubst_eq (t t' u u' : Term) (x : Atom) (ht : AlphaEq t t') (hu : AlphaEq u u') :
    AlphaEq (msubst t u x) (msubst t' u' x) :=
  (aeq_msubst_in t u u' x hu).trans (aeq_msubst_out t t' u' x ht)

private lemma swap_msubst_notin_rhs {x y z w x0 x1 : Atom} {t1 u : Term}
    (hx0u : x0 ∉ u.fv) (hx0t1 : x0 = w ∨ x0 ∉ t1.fv)
    (hx1t1 : x1 = vswap x y w ∨ x1 ∉ (swap x y t1).fv) (hEq : vswap x y x0 ≠ x1) :
    vswap x y x0 ∉
      (msubst (swap (vswap x y w) x1 (swap x y t1)) (swap x y u) (vswap x y z)).fv := by
  refine notin_fv_msubst (notin_fv_nom_equivariance u x0 x y hx0u) (Or.inr ?_)
  have hmem : vswap x y x0 ∉ (swap x y t1).fv ∨ vswap x y x0 = vswap x y w := by
    rcases hx0t1 with h0w | hnt
    · exact Or.inr (congrArg (vswap x y) h0w)
    · exact Or.inl (notin_fv_nom_equivariance t1 x0 x y hnt)
  rw [mem_fv_swap_iff]
  rcases hmem with hnt | heqw
  · by_cases hxw : vswap x y x0 = vswap x y w
    · rw [hxw, vswap_left]
      rcases hx1t1 with h1w | h1t
      · exact absurd h1w (by rw [← hxw]; exact Ne.symm hEq)
      · exact h1t
    · rwa [vswap_of_ne hxw hEq]
  · rw [heqw, vswap_left]
    rcases hx1t1 with h1w | h1t
    · exact absurd (heqw.trans h1w.symm) hEq
    · exact h1t

private lemma swap_msubst_body_aeq {x y w x0 x1 : Atom} {t1 : Term}
    (hx0t1 : x0 = w ∨ x0 ∉ t1.fv) (hx1t1 : x1 = vswap x y w ∨ x1 ∉ (swap x y t1).fv) :
    AlphaEq (swap x y (swap w x0 t1))
      (swap x1 (vswap x y x0) (swap (vswap x y w) x1 (swap x y t1))) := by
  rw [swap_equivariance]
  by_cases hxw : vswap x y x0 = vswap x y w
  · rw [hxw, swap_id, swap_symmetric _ x1 (vswap x y w), swap_involutive]
  · by_cases h1w : x1 = vswap x y w
    · rw [h1w, swap_id, swap_symmetric _ (vswap x y w) (vswap x y x0)]
    · have hx0t : vswap x y x0 ∉ (swap x y t1).fv := by
        rcases hx0t1 with h0w | hnt
        · exact absurd (congrArg (vswap x y) h0w) hxw
        · exact notin_fv_nom_equivariance t1 x0 x y hnt
      have hx1t : x1 ∉ (swap x y t1).fv := hx1t1.resolve_left h1w
      have hmerge := aeq_swap_swap (swap x y t1) x1 (vswap x y w) (vswap x y x0) hx0t hx1t
      rw [swap_symmetric _ (vswap x y x0) x1,
        swap_symmetric (swap x y t1) x1 (vswap x y w),
        swap_symmetric (swap x y t1) (vswap x y x0) (vswap x y w)] at hmerge
      exact hmerge.symm

/-- Equivariance of metasubstitution under atom swapping (`swap_subst_rec_fun`, `swap_m_subst`):
$(x\ y)(\{z := u\}\,t) =_\alpha \{\vswap{x}{y}{z} := (x\ y)\,u\}\,((x\ y)\,t)$. -/
theorem swap_msubst (x y z : Atom) (t u : Term) :
    AlphaEq (swap x y (msubst t u z))
      (msubst (swap x y t) (swap x y u) (vswap x y z)) := by
  revert x y z u
  refine Term.size_induction
    (P := fun t ↦ ∀ (x y z : Atom) (u : Term),
      AlphaEq (swap x y (msubst t u z))
        (msubst (swap x y t) (swap x y u) (vswap x y z)))
    (fun t ih ↦ ?_) t
  intro x y z u
  cases t with
  | var w =>
    simp only [msubst_var, swap_var]
    by_cases hzw : z = w
    · subst hzw; simp [AlphaEq.refl]
    · simp [hzw, vswap_neq hzw, AlphaEq.var]
  | abs w t1 =>
    by_cases hzw : z = w
    · subst hzw; simp only [msubst_abs_eq, swap_abs]; exact AlphaEq.refl _
    · have hneq : vswap x y z ≠ vswap x y w := vswap_neq hzw
      rw [msubst_abs_of_ne hzw, swap_abs, swap_abs, msubst_abs_of_ne hneq]
      dsimp only
      let x0 := freshAtom (u.fv ∪ (abs w t1).fv ∪ {z})
      let x1 := freshAtom
        ((swap x y u).fv ∪ (abs (vswap x y w) (swap x y t1)).fv ∪ {vswap x y z})
      have hx0 : x0 ∉ u.fv ∪ (abs w t1).fv ∪ {z} := freshAtom_not_mem _
      have hx1 : x1 ∉ (swap x y u).fv ∪ (abs (vswap x y w) (swap x y t1)).fv ∪ {vswap x y z} :=
        freshAtom_not_mem _
      simp only [Finset.mem_union, Finset.mem_singleton, fv_abs, Finset.mem_erase,
        not_or, not_and_or, not_not] at hx0 hx1
      have hih_lhs := ih (swap w x0 t1) (by simp) x y z u
      by_cases hEq : vswap x y x0 = x1
      · rw [hEq]
        refine AlphaEq.abs_same x1 ?_
        rwa [swap_equivariance, hEq] at hih_lhs
      · refine AlphaEq.abs_diff hEq
          (swap_msubst_notin_rhs hx0.1.1 hx0.1.2 hx1.1.2 hEq) ?_
        have hih_rhs := ih (swap (vswap x y w) x1 (swap x y t1)) (by simp)
          x1 (vswap x y x0) (vswap x y z) (swap x y u)
        rw [vswap_of_ne (Ne.symm hx1.2) (vswap_neq hx0.2).symm] at hih_rhs
        have hu_red := (swap_reduction (swap x y u) x1 (vswap x y x0)
          hx1.1.1 (notin_fv_nom_equivariance u x0 x y hx0.1.1)).symm
        exact (hih_lhs.trans (aeq_msubst_eq _ _ _ _ _
          (swap_msubst_body_aeq hx0.1.2 hx1.1.2) hu_red)).trans hih_rhs.symm
  | app t1 t2 =>
    simp only [msubst_app, swap_app]
    exact AlphaEq.app
      (ih t1 (by simp only [size_app]; omega) x y z u)
      (ih t2 (by simp only [size_app]; omega) x y z u)
  | sub t1 w t2 =>
    have iht2 := ih t2 (by simp only [size_sub]; omega) x y z u
    by_cases hzw : z = w
    · subst hzw
      simp only [msubst_sub_eq, swap_sub]
      exact AlphaEq.sub_same (vswap x y z) (AlphaEq.refl _) iht2
    · have hneq : vswap x y z ≠ vswap x y w := vswap_neq hzw
      rw [msubst_sub_of_ne hzw, swap_sub, swap_sub, msubst_sub_of_ne hneq]
      dsimp only
      let x0 := freshAtom (u.fv ∪ (sub t1 w t2).fv ∪ {z})
      let x1 := freshAtom
        ((swap x y u).fv ∪ (sub (swap x y t1) (vswap x y w) (swap x y t2)).fv ∪ {vswap x y z})
      have hx0 : x0 ∉ u.fv ∪ (sub t1 w t2).fv ∪ {z} := freshAtom_not_mem _
      have hx1 : x1 ∉ (swap x y u).fv ∪
          (sub (swap x y t1) (vswap x y w) (swap x y t2)).fv ∪ {vswap x y z} :=
        freshAtom_not_mem _
      simp only [Finset.mem_union, Finset.mem_singleton, fv_sub, Finset.mem_erase,
        not_or, not_and_or, not_not] at hx0 hx1
      have hih_lhs := ih (swap w x0 t1) (by simp only [swap_size_eq, size_sub]; omega) x y z u
      by_cases hEq : vswap x y x0 = x1
      · rw [hEq]
        refine AlphaEq.sub_same x1 ?_ iht2
        rwa [swap_equivariance, hEq] at hih_lhs
      · refine AlphaEq.sub_diff iht2 hEq
          (swap_msubst_notin_rhs hx0.1.1 hx0.1.2.1 hx1.1.2.1 hEq) ?_
        have hih_rhs := ih (swap (vswap x y w) x1 (swap x y t1))
          (by simp only [swap_size_eq, size_sub]; omega)
          x1 (vswap x y x0) (vswap x y z) (swap x y u)
        rw [vswap_of_ne (Ne.symm hx1.2) (vswap_neq hx0.2).symm] at hih_rhs
        have hu_red := (swap_reduction (swap x y u) x1 (vswap x y x0)
          hx1.1.1 (notin_fv_nom_equivariance u x0 x y hx0.1.1)).symm
        exact (hih_lhs.trans (aeq_msubst_eq _ _ _ _ _
          (swap_msubst_body_aeq hx0.1.2.1 hx1.1.2.1) hu_red)).trans hih_rhs.symm

private lemma msubst_binder_rename_body {x y z z0 : Atom} {t u : Term}
    (hzu : z ∉ u.fv) (hz0u : z0 ∉ u.fv) (hzx : z ≠ x) (hz0x : z0 ≠ x)
    (hzt : z = y ∨ z ∉ t.fv) (hz0t : z0 = y ∨ z0 ∉ t.fv) (heq : z0 ≠ z) :
    z0 ∉ (msubst (swap y z t) u x).fv ∧
      AlphaEq (msubst (swap y z0 t) u x) (swap z z0 (msubst (swap y z t) u x)) := by
  have hz0_notin : z0 ∉ (msubst (swap y z t) u x).fv := by
    refine notin_fv_msubst hz0u (Or.inr ?_)
    rw [mem_fv_swap_iff]
    by_cases hzy : z0 = y
    · rw [hzy, vswap_left]
      rcases hzt with h | hnt
      · exact absurd h (by rw [← hzy]; exact Ne.symm heq)
      · exact hnt
    · rw [vswap_of_ne hzy heq]
      exact hz0t.resolve_left hzy
  refine ⟨hz0_notin, ?_⟩
  have hsw := swap_msubst z z0 x (swap y z t) u
  rw [vswap_of_ne (Ne.symm hzx) (Ne.symm hz0x)] at hsw
  have hu_red : AlphaEq u (swap z z0 u) := (swap_reduction u z z0 hzu hz0u).symm
  have hbody : AlphaEq (swap y z0 t) (swap z z0 (swap y z t)) := by
    by_cases hz0y : z0 = y
    · rw [hz0y, swap_id, swap_symmetric _ z y, swap_involutive]
    · by_cases hzy : z = y
      · rw [hzy, swap_id]
      · have hmerge := aeq_swap_swap t z y z0 (hz0t.resolve_left hz0y) (hzt.resolve_left hzy)
        rw [swap_symmetric _ z0 z, swap_symmetric t z y, swap_symmetric t z0 y] at hmerge
        exact hmerge.symm
  exact (aeq_msubst_eq _ _ _ _ _ hbody hu_red).trans hsw.symm

/-- Propagation of metasubstitution beneath an abstraction using any sufficiently fresh binder `z`
(`m_subst_abs_neq`). -/
theorem msubst_abs_neq (t u : Term) (x y z : Atom) (hxy : x ≠ y)
    (hz : z ∉ u.fv ∪ (abs y t).fv ∪ {x}) :
    AlphaEq (msubst (abs y t) u x) (abs z (msubst (swap y z t) u x)) := by
  rw [msubst_abs_of_ne hxy]
  dsimp only
  let z0 := freshAtom (u.fv ∪ (abs y t).fv ∪ {x})
  have hz0 : z0 ∉ u.fv ∪ (abs y t).fv ∪ {x} := freshAtom_not_mem _
  simp only [Finset.mem_union, Finset.mem_singleton, fv_abs, Finset.mem_erase,
    not_or, not_and_or, not_not] at hz hz0
  by_cases heq : z0 = z
  · change AlphaEq (abs z0 (msubst (swap y z0 t) u x)) (abs z (msubst (swap y z t) u x))
    rw [heq]
  · obtain ⟨hz0_notin, hbody⟩ :=
      msubst_binder_rename_body hz.1.1 hz0.1.1 hz.2 hz0.2 hz.1.2 hz0.1.2 heq
    exact AlphaEq.abs_diff heq hz0_notin hbody

/-- Propagation of metasubstitution beneath an explicit substitution using any sufficiently fresh
binder `z` (`m_subst_sub_neq`). -/
theorem msubst_sub_neq (t1 t2 u : Term) (x y z : Atom) (hxy : x ≠ y)
    (hz : z ∉ u.fv ∪ (sub t1 y t2).fv ∪ {x}) :
    AlphaEq (msubst (sub t1 y t2) u x)
      (sub (msubst (swap y z t1) u x) z (msubst t2 u x)) := by
  rw [msubst_sub_of_ne hxy]
  dsimp only
  let z0 := freshAtom (u.fv ∪ (sub t1 y t2).fv ∪ {x})
  have hz0 : z0 ∉ u.fv ∪ (sub t1 y t2).fv ∪ {x} := freshAtom_not_mem _
  simp only [Finset.mem_union, Finset.mem_singleton, fv_sub, Finset.mem_erase,
    not_or, not_and_or, not_not] at hz hz0
  by_cases heq : z0 = z
  · change AlphaEq (sub (msubst (swap y z0 t1) u x) z0 (msubst t2 u x))
      (sub (msubst (swap y z t1) u x) z (msubst t2 u x))
    rw [heq]
  · obtain ⟨hz0_notin, hbody⟩ :=
      msubst_binder_rename_body hz.1.1 hz0.1.1 hz.2 hz0.2 hz.1.2.1 hz0.1.2.1 heq
    exact AlphaEq.sub_diff (AlphaEq.refl _) heq hz0_notin hbody

private lemma msubst_lemma_abs {t1' t2 t3 : Term} {z x y : Atom}
    (ih : ∀ (t' : Term), t'.size < (abs z t1').size → ∀ (t2' t3' : Term) (x' y' : Atom),
      x' ≠ y' → x' ∉ t3'.fv →
      AlphaEq (msubst (msubst t' t2' x') t3' y')
        (msubst (msubst t' t3' y') (msubst t2' t3' y') x'))
    (hxy : x ≠ y) (hx3 : x ∉ t3.fv) :
    AlphaEq (msubst (msubst (abs z t1') t2 x) t3 y)
      (msubst (msubst (abs z t1') t3 y) (msubst t2 t3 y) x) := by
  by_cases hzx : z = x
  · rw [hzx, msubst_abs_eq]
    have hx_notin : x ∉ (msubst (abs x t1') t3 y).fv := notin_fv_msubst hx3 (Or.inr (by simp))
    exact (msubst_notin (msubst (abs x t1') t3 y) (msubst t2 t3 y) x hx_notin).symm
  · let w := freshAtom (t3.fv ∪ t2.fv ∪ (abs z t1').fv ∪ {x} ∪ {y})
    have hw : w ∉ t3.fv ∪ t2.fv ∪ (abs z t1').fv ∪ {x} ∪ {y} := freshAtom_not_mem _
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hw
    have hw3 : w ∉ t3.fv := hw.1.1.1.1
    have hw2 : w ∉ t2.fv := hw.1.1.1.2
    have hw_abs : w ∉ (abs z t1').fv := hw.1.1.2
    have hwx : w ≠ x := hw.1.2
    have hwy : w ≠ y := hw.2
    have hw_m2 : w ∉ (msubst t2 t3 y).fv := notin_fv_msubst hw3 (Or.inr hw2)
    have hw_lhs1 : w ∉ t2.fv ∪ (abs z t1').fv ∪ {x} := by
      simp only [Finset.mem_union, Finset.mem_singleton, not_or]
      exact ⟨⟨hw2, hw_abs⟩, hwx⟩
    have hlhs1 := msubst_abs_neq t1' t2 x z w (Ne.symm hzx) hw_lhs1
    have hlhs3 : AlphaEq (msubst (abs w (msubst (swap z w t1') t2 x)) t3 y)
        (abs w (msubst (msubst (swap z w t1') t2 x) t3 y)) := by
      simpa [swap_id] using
        msubst_abs_neq (msubst (swap z w t1') t2 x) t3 y w w (Ne.symm hwy) (by simp [hw3, hwy])
    have hlhs := (aeq_msubst_out _ _ t3 y hlhs1).trans hlhs3
    by_cases hyz : y = z
    · rw [← hyz] at hlhs hw_abs hzx ⊢
      rw [msubst_abs_eq]
      have hw_rhs1 : w ∉ (msubst t2 t3 y).fv ∪ (abs y t1').fv ∪ {x} := by
        simp only [Finset.mem_union, Finset.mem_singleton, not_or]
        exact ⟨⟨hw_m2, hw_abs⟩, hwx⟩
      have hrhs := msubst_abs_neq t1' (msubst t2 t3 y) x y w (Ne.symm hzx) hw_rhs1
      have hy_notin_sw : y ∉ (swap y w t1').fv := by
        rw [fv_abs, Finset.mem_erase, not_and_or, not_not] at hw_abs
        exact fv_nom_swap w y t1' (hw_abs.resolve_left hwy)
      have hbody := (ih (swap y w t1') (by simp) t2 t3 x y hxy hx3).trans
        (aeq_msubst_out _ _ (msubst t2 t3 y) x (msubst_notin (swap y w t1') t3 y hy_notin_sw))
      exact hlhs.trans ((AlphaEq.abs_same w hbody).trans hrhs.symm)
    · have hw_rhs1 : w ∉ t3.fv ∪ (abs z t1').fv ∪ {y} := by
        simp only [Finset.mem_union, Finset.mem_singleton, not_or]
        exact ⟨⟨hw3, hw_abs⟩, hwy⟩
      have hrhs1 := msubst_abs_neq t1' t3 y z w hyz hw_rhs1
      have hrhs3 : AlphaEq (msubst (abs w (msubst (swap z w t1') t3 y)) (msubst t2 t3 y) x)
          (abs w (msubst (msubst (swap z w t1') t3 y) (msubst t2 t3 y) x)) := by
        simpa [swap_id] using
          msubst_abs_neq (msubst (swap z w t1') t3 y) (msubst t2 t3 y) x w w
            (Ne.symm hwx) (by simp [hw_m2, hwx])
      have hrhs := (aeq_msubst_out _ _ (msubst t2 t3 y) x hrhs1).trans hrhs3
      have hbody := ih (swap z w t1') (by simp) t2 t3 x y hxy hx3
      exact hlhs.trans ((AlphaEq.abs_same w hbody).trans hrhs.symm)

private lemma msubst_lemma_sub_eq {u1 u2 t2 t3 : Term} {x y : Atom}
    (ihu2 : AlphaEq (msubst (msubst u2 t2 x) t3 y) (msubst (msubst u2 t3 y) (msubst t2 t3 y) x))
    (hxy : x ≠ y) (hx3 : x ∉ t3.fv) :
    AlphaEq (msubst (msubst (sub u1 x u2) t2 x) t3 y)
      (msubst (msubst (sub u1 x u2) t3 y) (msubst t2 t3 y) x) := by
  rw [msubst_sub_eq]
  let w := freshAtom
    (t3.fv ∪ (sub u1 x (msubst u2 t2 x)).fv ∪ (sub u1 x u2).fv ∪ {x} ∪ {y})
  have hw : w ∉ t3.fv ∪ (sub u1 x (msubst u2 t2 x)).fv ∪ (sub u1 x u2).fv ∪ {x} ∪ {y} :=
    freshAtom_not_mem _
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hw
  have hw3 : w ∉ t3.fv := hw.1.1.1.1
  have hw_subL : w ∉ (sub u1 x (msubst u2 t2 x)).fv := hw.1.1.1.2
  have hw_subR : w ∉ (sub u1 x u2).fv := hw.1.1.2
  have hwx : w ≠ x := hw.1.2
  have hwy : w ≠ y := hw.2
  have hw_L : w ∉ t3.fv ∪ (sub u1 x (msubst u2 t2 x)).fv ∪ {y} := by
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨hw3, hw_subL⟩, hwy⟩
  have hw_R : w ∉ t3.fv ∪ (sub u1 x u2).fv ∪ {y} := by
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨hw3, hw_subR⟩, hwy⟩
  have hlhs := msubst_sub_neq u1 (msubst u2 t2 x) t3 y x w hxy.symm hw_L
  have hrhs1 := msubst_sub_neq u1 u2 t3 y x w hxy.symm hw_R
  have hrhs2 := aeq_msubst_out _ _ (msubst t2 t3 y) x hrhs1
  have hx_notin_body : x ∉ (msubst (swap x w u1) t3 y).fv := by
    refine notin_fv_msubst hx3 (Or.inr ?_)
    simp only [fv_sub, Finset.mem_union, Finset.mem_erase, not_or, not_and_or, not_not] at hw_subR
    exact fv_nom_swap w x u1 (hw_subR.1.resolve_left hwx)
  let w' := freshAtom ((msubst t2 t3 y).fv ∪
    (sub (msubst (swap x w u1) t3 y) w (msubst u2 t3 y)).fv ∪ {x})
  have hw' : w' ∉ (msubst t2 t3 y).fv ∪
      (sub (msubst (swap x w u1) t3 y) w (msubst u2 t3 y)).fv ∪ {x} := freshAtom_not_mem _
  have hrhs3 := msubst_sub_neq _ _ (msubst t2 t3 y) x w w' hwx.symm hw'
  simp only [Finset.mem_union, Finset.mem_singleton, fv_sub, Finset.mem_erase,
    not_or, not_and_or, not_not] at hw'
  have hx_notin_sw : x ∉ (swap w w' (msubst (swap x w u1) t3 y)).fv := by
    have := notin_fv_nom_equivariance (msubst (swap x w u1) t3 y) x w w' hx_notin_body
    rwa [vswap_of_ne hwx.symm (Ne.symm hw'.2)] at this
  have hnoop := msubst_notin (swap w w' (msubst (swap x w u1) t3 y)) (msubst t2 t3 y) x hx_notin_sw
  have hrhs4 : AlphaEq
      (sub (swap w w' (msubst (swap x w u1) t3 y)) w' (msubst (msubst u2 t3 y) (msubst t2 t3 y) x))
      (sub (msubst (swap x w u1) t3 y) w (msubst (msubst u2 t3 y) (msubst t2 t3 y) x)) := by
    by_cases hww' : w' = w
    · rw [hww', swap_id]
    · exact AlphaEq.sub_diff (AlphaEq.refl _) hww' (hw'.1.2.1.resolve_left hww') (AlphaEq.refl _)
  have hrhs := hrhs2.trans (hrhs3.trans ((AlphaEq.sub_same w' hnoop (AlphaEq.refl _)).trans hrhs4))
  exact hlhs.trans ((AlphaEq.sub_same w (AlphaEq.refl _) ihu2).trans hrhs.symm)

private lemma msubst_lemma_sub_ne {u1 u2 t2 t3 : Term} {z x y : Atom}
    (ih1 : ∀ (t' : Term), t'.size = u1.size → ∀ (t2' t3' : Term) (x' y' : Atom),
      x' ≠ y' → x' ∉ t3'.fv →
      AlphaEq (msubst (msubst t' t2' x') t3' y')
        (msubst (msubst t' t3' y') (msubst t2' t3' y') x'))
    (ihu2 : AlphaEq (msubst (msubst u2 t2 x) t3 y) (msubst (msubst u2 t3 y) (msubst t2 t3 y) x))
    (hzx : z ≠ x) (hxy : x ≠ y) (hx3 : x ∉ t3.fv) :
    AlphaEq (msubst (msubst (sub u1 z u2) t2 x) t3 y)
      (msubst (msubst (sub u1 z u2) t3 y) (msubst t2 t3 y) x) := by
  let w := freshAtom (t3.fv ∪ t2.fv ∪ (sub u1 z u2).fv ∪ {x} ∪ {y})
  have hw : w ∉ t3.fv ∪ t2.fv ∪ (sub u1 z u2).fv ∪ {x} ∪ {y} := freshAtom_not_mem _
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hw
  have hw3 : w ∉ t3.fv := hw.1.1.1.1
  have hw2 : w ∉ t2.fv := hw.1.1.1.2
  have hw_sub : w ∉ (sub u1 z u2).fv := hw.1.1.2
  have hwx : w ≠ x := hw.1.2
  have hwy : w ≠ y := hw.2
  have hw_m2 : w ∉ (msubst t2 t3 y).fv := notin_fv_msubst hw3 (Or.inr hw2)
  have hw_u2 : w ∉ u2.fv := by
    simp only [fv_sub, Finset.mem_union, not_or] at hw_sub
    exact hw_sub.2
  have hw_mu2x : w ∉ (msubst u2 t2 x).fv := notin_fv_msubst hw2 (Or.inr hw_u2)
  have hw_mu2y : w ∉ (msubst u2 t3 y).fv := notin_fv_msubst hw3 (Or.inr hw_u2)
  have hw_lhs1 : w ∉ t2.fv ∪ (sub u1 z u2).fv ∪ {x} := by
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨hw2, hw_sub⟩, hwx⟩
  have hlhs1 := msubst_sub_neq u1 u2 t2 x z w (Ne.symm hzx) hw_lhs1
  have hlhs3 : AlphaEq (msubst (sub (msubst (swap z w u1) t2 x) w (msubst u2 t2 x)) t3 y)
      (sub (msubst (msubst (swap z w u1) t2 x) t3 y) w (msubst (msubst u2 t2 x) t3 y)) := by
    simpa [swap_id] using
      msubst_sub_neq (msubst (swap z w u1) t2 x) (msubst u2 t2 x) t3 y w w
        (Ne.symm hwy) (by simp [hw3, hw_mu2x, hwy])
  have hlhs := (aeq_msubst_out _ _ t3 y hlhs1).trans hlhs3
  by_cases hyz : y = z
  · rw [← hyz] at hlhs hw_sub hzx ⊢
    rw [msubst_sub_eq]
    have hw_rhs1 : w ∉ (msubst t2 t3 y).fv ∪ (sub u1 y (msubst u2 t3 y)).fv ∪ {x} := by
      simp only [fv_sub, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton,
        not_or, not_and_or, not_not] at hw_sub ⊢
      exact ⟨⟨hw_m2, hw_sub.1, hw_mu2y⟩, hwx⟩
    have hrhs := msubst_sub_neq u1 (msubst u2 t3 y) (msubst t2 t3 y) x y w (Ne.symm hzx) hw_rhs1
    have hy_notin_sw : y ∉ (swap y w u1).fv := by
      simp only [fv_sub, Finset.mem_union, Finset.mem_erase, not_or, not_and_or, not_not] at hw_sub
      exact fv_nom_swap w y u1 (hw_sub.1.resolve_left hwy)
    have hbody := (ih1 (swap y w u1) (swap_size_eq y w u1) t2 t3 x y hxy hx3).trans
      (aeq_msubst_out _ _ (msubst t2 t3 y) x (msubst_notin (swap y w u1) t3 y hy_notin_sw))
    exact hlhs.trans ((AlphaEq.sub_same w hbody ihu2).trans hrhs.symm)
  · have hw_rhs1 : w ∉ t3.fv ∪ (sub u1 z u2).fv ∪ {y} := by
      simp only [Finset.mem_union, Finset.mem_singleton, not_or]
      exact ⟨⟨hw3, hw_sub⟩, hwy⟩
    have hrhs1 := msubst_sub_neq u1 u2 t3 y z w hyz hw_rhs1
    have hrhs3 : AlphaEq
        (msubst (sub (msubst (swap z w u1) t3 y) w (msubst u2 t3 y)) (msubst t2 t3 y) x)
        (sub (msubst (msubst (swap z w u1) t3 y) (msubst t2 t3 y) x) w
          (msubst (msubst u2 t3 y) (msubst t2 t3 y) x)) := by
      simpa [swap_id] using
        msubst_sub_neq (msubst (swap z w u1) t3 y) (msubst u2 t3 y) (msubst t2 t3 y) x w w
          (Ne.symm hwx) (by simp [hw_m2, hw_mu2y, hwx])
    have hrhs := (aeq_msubst_out _ _ (msubst t2 t3 y) x hrhs1).trans hrhs3
    have hbody := ih1 (swap z w u1) (swap_size_eq z w u1) t2 t3 x y hxy hx3
    exact hlhs.trans ((AlphaEq.sub_same w hbody ihu2).trans hrhs.symm)

/-- The Substitution Lemma for nominal $\lambda$-terms with explicit substitutions
(`m_subst_lemma`): if $x \neq y$ and $x \notin \mathrm{fv}(t_3)$, then
$\{y := t_3\}(\{x := t_2\}\,t_1) =_\alpha \{x := \{y := t_3\}\,t_2\}(\{y := t_3\}\,t_1)$. -/
theorem msubst_lemma (t1 t2 t3 : Term) (x y : Atom) (hxy : x ≠ y) (hx3 : x ∉ t3.fv) :
    AlphaEq (msubst (msubst t1 t2 x) t3 y)
      (msubst (msubst t1 t3 y) (msubst t2 t3 y) x) := by
  revert t2 t3 x y
  refine Term.size_induction
    (P := fun t1 ↦ ∀ (t2 t3 : Term) (x y : Atom), x ≠ y → x ∉ t3.fv →
      AlphaEq (msubst (msubst t1 t2 x) t3 y)
        (msubst (msubst t1 t3 y) (msubst t2 t3 y) x))
    (fun t1 ih ↦ ?_) t1
  intro t2 t3 x y hxy hx3
  cases t1 with
  | var z =>
    simp only [msubst_var]
    by_cases hxz : x = z
    · subst hxz; simp [hxy.symm, AlphaEq.refl]
    · by_cases hyz : y = z
      · subst hyz
        simp only [hxz, ↓reduceIte, msubst_var]
        exact (msubst_notin t3 (msubst t2 t3 y) x hx3).symm
      · simp [hxz, hyz, AlphaEq.var]
  | abs z t1' =>
    exact msubst_lemma_abs ih hxy hx3
  | app u1 u2 =>
    simp only [msubst_app]
    exact AlphaEq.app
      (ih u1 (by simp only [size_app]; omega) t2 t3 x y hxy hx3)
      (ih u2 (by simp only [size_app]; omega) t2 t3 x y hxy hx3)
  | sub u1 z u2 =>
    have ihu2 := ih u2 (by simp only [size_sub]; omega) t2 t3 x y hxy hx3
    by_cases hzx : z = x
    · subst hzx
      exact msubst_lemma_sub_eq ihu2 hxy hx3
    · exact msubst_lemma_sub_ne
        (fun t' hsz ↦ ih t' (by simp only [size_sub, hsz]; omega)) ihu2 hzx hxy hx3

end Term

end Papers.arxiv_2309_13801
