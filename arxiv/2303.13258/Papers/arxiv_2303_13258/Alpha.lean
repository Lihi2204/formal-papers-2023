module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastián Urciuoli, "A Formal Proof of the Strong Normalization Theorem for System T in Agda",
arXiv:2303.13258 (EPTCS 376, 2023, pp. 81-99, DOI: 10.4204/EPTCS.376.8),
https://arxiv.org/abs/2303.13258. Original paper copyright (c) 2023 Sebastián Urciuoli, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_13258/README.md. -/

public import Papers.arxiv_2303_13258.Syntax

/-!
# Alpha-Conversion for First-Order Lambda Terms

This module formalizes inductive alpha-conversion `Alpha` on first-order lambda terms with
constants, characterizes it via equality after canonical identity substitution `M.subst Subst.iota`,
establishes that it is an equivalence relation preserving term size and free/fresh variables, and
proves inversion, substitution compatibility, and substitution composition laws.

Because Stoughton's substitution `Term.subst` deterministically renames every bound variable to the
least fresh natural number, two terms are alpha-convertible if and only if they become strictly
equal under `Subst.iota`. This characterization yields concise proofs of equivalence, strict
invariance of `M.subst σ` under alpha-conversion of `M`, and the unary-multiple substitution
composition law up to alpha-conversion.

## Main declarations

- `Papers.arxiv_2303_13258.Alpha`: inductive alpha-conversion relation with symmetric renaming
  in abstractions.
- `Papers.arxiv_2303_13258.Alpha.subst_iota_eq`,
  `Papers.arxiv_2303_13258.alpha_of_subst_iota_eq`,
  `Papers.arxiv_2303_13258.alpha_iff_subst_iota_eq`: characterization of alpha-conversion as
  strict equality after applying `Subst.iota`.
- `Papers.arxiv_2303_13258.Alpha.refl`, `Papers.arxiv_2303_13258.Alpha.symm`,
  `Papers.arxiv_2303_13258.Alpha.trans`, `Papers.arxiv_2303_13258.Alpha.equivalence`:
  equivalence relation structure on `Alpha`.
- `Papers.arxiv_2303_13258.Alpha.subst_iota`, `Papers.arxiv_2303_13258.Alpha.subst_iota_left`:
  alpha-convertibility between any term and its canonical image under `Subst.iota`.
- `Papers.arxiv_2303_13258.Alpha.size_eq`, `Papers.arxiv_2303_13258.Alpha.free_iff`,
  `Papers.arxiv_2303_13258.Alpha.fresh_iff`: invariance of structural size, free variables, and
  freshness under alpha-conversion.
- `Papers.arxiv_2303_13258.alpha_k_left_iff`, `Papers.arxiv_2303_13258.alpha_k_right_iff`,
  `Papers.arxiv_2303_13258.alpha_v_left_iff`, `Papers.arxiv_2303_13258.alpha_v_right_iff`,
  `Papers.arxiv_2303_13258.alpha_app_iff`, `Papers.arxiv_2303_13258.alpha_app_left_iff`,
  `Papers.arxiv_2303_13258.alpha_app_right_iff`, `Papers.arxiv_2303_13258.alpha_lam_left_iff`,
  `Papers.arxiv_2303_13258.alpha_lam_right_iff`: structural inversion lemmas for `Alpha`.
- `Papers.arxiv_2303_13258.Alpha.subst_right`,
  `Papers.arxiv_2303_13258.Alpha.subst_congr_left`,
  `Papers.arxiv_2303_13258.Alpha.subst_congr`, `Papers.arxiv_2303_13258.Alpha.subst1_congr`,
  `Papers.arxiv_2303_13258.alpha_subst_subst1_of_freshRestr`,
  `Papers.arxiv_2303_13258.Alpha.lam_subst_comm`,
  `Papers.arxiv_2303_13258.Alpha.subst_beta_comm`,
  `Papers.arxiv_2303_13258.Alpha.lam_inv_subst1`,
  `Papers.arxiv_2303_13258.Alpha.subst1_of_lam_alpha`,
  `Papers.arxiv_2303_13258.Alpha.lam_renaming`, `Papers.arxiv_2303_13258.Alpha.lam_congr`:
  substitution compatibility, composition, beta commutation, and binder renaming laws.
- `Papers.arxiv_2303_13258.exists_alpha_ne`, `Papers.arxiv_2303_13258.not_alpha_v_zero_one`:
  non-degeneracy and non-triviality witnesses.

## Source correspondence

- `main.tex` (`arXiv:2303.13258`, EPTCS 376, 2023):
  -  (lines 348–389): `Alpha`, `Alpha.equivalence`, `Alpha.subst_iota`,
    `alpha_subst_subst1_of_freshRestr`.
  - : `Alpha.subst_iota`.
  - : `alpha_subst_subst1_of_freshRestr`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13258

universe u

/-! ### Inductive Alpha-Conversion -/

/-- Inductive alpha-conversion on first-order lambda terms with constants, defined symmetrically on
abstractions by renaming both bound variables to a common fresh variable. -/
inductive Alpha {C : Type u} : Term C → Term C → Prop where
  /-- Identical constants are alpha-convertible. -/
  | k (c : C) : Alpha (.k c) (.k c)
  /-- Identical variables are alpha-convertible. -/
  | v (x : ℕ) : Alpha (.v x) (.v x)
  /-- Applications are alpha-convertible when their subterms are alpha-convertible. -/
  | app {M M' N N' : Term C} : Alpha M M' → Alpha N N' → Alpha (.app M N) (.app M' N')
  /-- Abstractions are alpha-convertible when renaming both binders to a common fresh variable
  yields alpha-convertible bodies. -/
  | lam {M M' : Term C} {x x' y : ℕ} :
      Fresh y (.lam x M) → Fresh y (.lam x' M') →
      Alpha (M.subst1 (.v y) x) (M'.subst1 (.v y) x') →
      Alpha (.lam x M) (.lam x' M')

/-! ### Characterization via `Subst.iota` and Equivalence -/

private theorem freshRestr_iota_iff {C : Type u} {x : ℕ} {M : Term C} :
    FreshRestr x Subst.iota M ↔ Fresh x M := by
  rw [freshRestr_iff, fresh_iff_not_free]
  refine ⟨fun h hfree ↦ by simpa using h x hfree, fun hnf y hy ↦ ?_⟩
  simp only [Subst.iota_apply, fresh_v_iff]
  exact fun hxy ↦ hnf (hxy ▸ hy)

private theorem free_lam_iff_of_fresh_subst1 {C : Type u} {x y n : ℕ} {M : Term C}
    (hy : Fresh y (.lam x M)) :
    Free n (.lam x M) ↔ n ≠ y ∧ Free n ((M.subst1 (.v y) x).subst Subst.iota) := by
  have hsub : Free n ((M.subst1 (.v y) x).subst Subst.iota) ↔
      Free n (M.subst1 (.v y) x) := by
    simp [free_subst_iff]
  rw [hsub, Term.subst1_def, free_subst_iff, free_lam_iff]
  constructor
  · rintro ⟨hnx, hnM⟩
    refine ⟨fun heq ↦ (fresh_iff_not_free.mp hy) (heq ▸ Free.lam hnx hnM), n, hnM, ?_⟩
    rw [Subst.update_of_ne Subst.iota (Ne.symm hnx)]
    simp
  · rintro ⟨hny, w, hwM, hnw⟩
    by_cases hxw : x = w
    · subst hxw
      rw [Subst.update_self, free_v_iff] at hnw
      exact False.elim (hny hnw)
    · rw [Subst.update_of_ne Subst.iota hxw, Subst.iota_apply, free_v_iff] at hnw
      subst hnw
      exact ⟨Ne.symm hxw, hwM⟩

private theorem subst1_subst1_var_eq {C : Type u} {x y : ℕ} {M N : Term C}
    (hy : Fresh y (.lam x M)) :
    (M.subst1 (.v y) x).subst1 N y = M.subst1 N x := by
  rw [Term.subst1_def, Term.subst1_def, Term.subst1_def, subst_comp]
  apply subst_eq_of_agree
  intro w hw
  by_cases hxw : x = w
  · subst hxw
    simp
  · rw [Subst.update_of_ne Subst.iota hxw, Subst.update_of_ne Subst.iota hxw]
    have hyw : y ≠ w := fun heq ↦ (fresh_iff_not_free.mp hy) (heq ▸ Free.lam (Ne.symm hxw) hw)
    simp [Subst.update_of_ne Subst.iota hyw]

/-- Alpha-convertible terms become strictly equal under the canonical identity substitution
`Subst.iota`. -/
theorem Alpha.subst_iota_eq {C : Type u} {M N : Term C} (h : Alpha M N) :
    M.subst Subst.iota = N.subst Subst.iota := by
  induction h with
  | k c => rfl
  | v x => rfl
  | app _ _ ihM ihN => simp [ihM, ihN]
  | @lam M M' x x' y hyM hyM' _ ih =>
    have hfree : ∀ n, Free n (.lam x M) ↔ Free n (.lam x' M') := fun n ↦ by
      rw [free_lam_iff_of_fresh_subst1 hyM, free_lam_iff_of_fresh_subst1 hyM', ih]
    have hchi : chooseFresh Subst.iota (.lam x M) = chooseFresh Subst.iota (.lam x' M') :=
      chooseFresh_eq_of_free_fv_iff fun n ↦ by simp [hfree]
    simp only [Term.subst_lam, hchi]
    congr 1
    let z := chooseFresh Subst.iota (.lam x' M')
    change M.subst1 (.v z) x = M'.subst1 (.v z) x'
    rw [← subst1_subst1_var_eq hyM, ← subst1_subst1_var_eq hyM',
      Term.subst1_def (M.subst1 (.v y) x), Term.subst1_def (M'.subst1 (.v y) x'),
      ← subst_iota_subst (M.subst1 (.v y) x), ← subst_iota_subst (M'.subst1 (.v y) x'), ih]

/-- Terms that become strictly equal under `Subst.iota` are alpha-convertible. -/
theorem alpha_of_subst_iota_eq {C : Type u} {M N : Term C}
    (h : M.subst Subst.iota = N.subst Subst.iota) : Alpha M N := by
  match M, N with
  | .k c, .k c' =>
    simp only [Term.subst_k, Term.k.injEq] at h
    exact h ▸ Alpha.k c
  | .v x, .v x' =>
    simp only [Term.subst_v, Subst.iota_apply, Term.v.injEq] at h
    exact h ▸ Alpha.v x
  | .app M₁ M₂, .app N₁ N₂ =>
    simp only [Term.subst_app, Term.app.injEq] at h
    exact Alpha.app (alpha_of_subst_iota_eq h.1) (alpha_of_subst_iota_eq h.2)
  | .lam x M₁, .lam x' N₁ =>
    simp only [Term.subst_lam, Term.lam.injEq] at h
    rcases h with ⟨hchi, hbody⟩
    have hyM : Fresh (chooseFresh Subst.iota (.lam x M₁)) (.lam x M₁) :=
      chooseFresh_iota_fresh (.lam x M₁)
    have hyN : Fresh (chooseFresh Subst.iota (.lam x M₁)) (.lam x' N₁) :=
      hchi ▸ chooseFresh_iota_fresh (.lam x' N₁)
    rw [← hchi] at hbody
    have hbody' :
        (M₁.subst1 (.v (chooseFresh Subst.iota (.lam x M₁))) x).subst Subst.iota =
          (N₁.subst1 (.v (chooseFresh Subst.iota (.lam x M₁))) x').subst Subst.iota := by
      rw [Term.subst1_def, Term.subst1_def, hbody]
    exact Alpha.lam hyM hyN (alpha_of_subst_iota_eq hbody')
  | .k _, .v _ | .k _, .app _ _ | .k _, .lam _ _
  | .v _, .k _ | .v _, .app _ _ | .v _, .lam _ _
  | .app _ _, .k _ | .app _ _, .v _ | .app _ _, .lam _ _
  | .lam _ _, .k _ | .lam _ _, .v _ | .lam _ _, .app _ _ => simp at h
termination_by M.size
decreasing_by
  · simp only [Term.size_app]; omega
  · simp only [Term.size_app]; omega
  · rw [size_subst1_var]; simp only [Term.size_lam]; omega

/-- Two lambda terms are alpha-convertible if and only if they have the same canonical image under
`Subst.iota`. -/
theorem alpha_iff_subst_iota_eq {C : Type u} {M N : Term C} :
    Alpha M N ↔ M.subst Subst.iota = N.subst Subst.iota :=
  ⟨Alpha.subst_iota_eq, alpha_of_subst_iota_eq⟩

/-- Alpha-conversion is reflexive. -/
@[refl]
theorem Alpha.refl {C : Type u} (M : Term C) : Alpha M M :=
  alpha_iff_subst_iota_eq.mpr rfl

/-- Alpha-conversion is symmetric. -/
@[symm]
theorem Alpha.symm {C : Type u} {M N : Term C} (h : Alpha M N) : Alpha N M :=
  alpha_iff_subst_iota_eq.mpr (alpha_iff_subst_iota_eq.mp h).symm

/-- Alpha-conversion is transitive. -/
theorem Alpha.trans {C : Type u} {M N P : Term C} (h₁ : Alpha M N) (h₂ : Alpha N P) :
    Alpha M P :=
  alpha_iff_subst_iota_eq.mpr
    ((alpha_iff_subst_iota_eq.mp h₁).trans (alpha_iff_subst_iota_eq.mp h₂))

/-- Alpha-conversion is an equivalence relation on `Term C`. -/
theorem Alpha.equivalence {C : Type u} : Equivalence (@Alpha C) :=
  ⟨Alpha.refl, Alpha.symm, Alpha.trans⟩

/-- Every lambda term is alpha-convertible to its image under the identity substitution
`Subst.iota`. -/
theorem Alpha.subst_iota {C : Type u} (M : Term C) : Alpha M (M.subst Subst.iota) :=
  alpha_iff_subst_iota_eq.mpr (subst_iota_idem M).symm

/-- The image of a lambda term under `Subst.iota` is alpha-convertible to the original term. -/
theorem Alpha.subst_iota_left {C : Type u} (M : Term C) : Alpha (M.subst Subst.iota) M :=
  (Alpha.subst_iota M).symm

/-- Alpha-convertible terms have equal structural size. -/
theorem Alpha.size_eq {C : Type u} {M N : Term C} (h : Alpha M N) : M.size = N.size := by
  have hM : (M.subst Subst.iota).size = M.size :=
    size_subst_of_var M (fun x ↦ ⟨x, rfl⟩)
  have hN : (N.subst Subst.iota).size = N.size :=
    size_subst_of_var N (fun x ↦ ⟨x, rfl⟩)
  rw [← hM, ← hN, h.subst_iota_eq]

/-- Alpha-convertible terms have the same fresh variables. -/
theorem Alpha.fresh_iff {C : Type u} {M N : Term C} (h : Alpha M N) {x : ℕ} :
    Fresh x M ↔ Fresh x N := by
  rw [← freshRestr_iota_iff, ← fresh_subst_iff, h.subst_iota_eq, fresh_subst_iff,
    freshRestr_iota_iff]

/-- Alpha-convertible terms have the same free variables. -/
theorem Alpha.free_iff {C : Type u} {M N : Term C} (h : Alpha M N) {x : ℕ} :
    Free x M ↔ Free x N := by
  rw [free_iff_not_fresh, free_iff_not_fresh, h.fresh_iff]

/-! ### Inversion Lemmas -/

@[simp, grind =]
theorem alpha_k_left_iff {C : Type u} {c : C} {N : Term C} :
    Alpha (.k c) N ↔ N = .k c :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ Alpha.k c⟩

@[simp, grind =]
theorem alpha_k_right_iff {C : Type u} {M : Term C} {c : C} :
    Alpha M (.k c) ↔ M = .k c :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ Alpha.k c⟩

@[simp, grind =]
theorem alpha_v_left_iff {C : Type u} {x : ℕ} {N : Term C} :
    Alpha (.v x) N ↔ N = .v x :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ Alpha.v x⟩

@[simp, grind =]
theorem alpha_v_right_iff {C : Type u} {M : Term C} {x : ℕ} :
    Alpha M (.v x) ↔ M = .v x :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ Alpha.v x⟩

@[simp, grind =]
theorem alpha_app_iff {C : Type u} {M₁ M₂ N₁ N₂ : Term C} :
    Alpha (.app M₁ M₂) (.app N₁ N₂) ↔ Alpha M₁ N₁ ∧ Alpha M₂ N₂ :=
  ⟨fun h ↦ by cases h with | app h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ Alpha.app h₁ h₂⟩

/-- Left inversion for alpha-conversion on an application. -/
theorem alpha_app_left_iff {C : Type u} {M₁ M₂ N : Term C} :
    Alpha (.app M₁ M₂) N ↔ ∃ N₁ N₂, N = .app N₁ N₂ ∧ Alpha M₁ N₁ ∧ Alpha M₂ N₂ :=
  ⟨fun h ↦ by cases h with | app h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩,
    fun ⟨_, _, h, h₁, h₂⟩ ↦ h ▸ Alpha.app h₁ h₂⟩

/-- Right inversion for alpha-conversion on an application. -/
theorem alpha_app_right_iff {C : Type u} {M N₁ N₂ : Term C} :
    Alpha M (.app N₁ N₂) ↔ ∃ M₁ M₂, M = .app M₁ M₂ ∧ Alpha M₁ N₁ ∧ Alpha M₂ N₂ :=
  ⟨fun h ↦ by cases h with | app h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩,
    fun ⟨_, _, h, h₁, h₂⟩ ↦ h ▸ Alpha.app h₁ h₂⟩

/-- Left inversion for alpha-conversion on a lambda abstraction. -/
theorem alpha_lam_left_iff {C : Type u} {x : ℕ} {M N : Term C} :
    Alpha (.lam x M) N ↔
      ∃ x' M' y, N = .lam x' M' ∧ Fresh y (.lam x M) ∧ Fresh y (.lam x' M') ∧
        Alpha (M.subst1 (.v y) x) (M'.subst1 (.v y) x') :=
  ⟨fun h ↦ by cases h with | lam hyM hyM' hbody => exact ⟨_, _, _, rfl, hyM, hyM', hbody⟩,
    fun ⟨_, _, _, h, hyM, hyM', hbody⟩ ↦ h ▸ Alpha.lam hyM hyM' hbody⟩

/-- Right inversion for alpha-conversion on a lambda abstraction. -/
theorem alpha_lam_right_iff {C : Type u} {M : Term C} {x' : ℕ} {N : Term C} :
    Alpha M (.lam x' N) ↔
      ∃ x M' y, M = .lam x M' ∧ Fresh y (.lam x M') ∧ Fresh y (.lam x' N) ∧
        Alpha (M'.subst1 (.v y) x) (N.subst1 (.v y) x') :=
  ⟨fun h ↦ by cases h with | lam hyM hyN hbody => exact ⟨_, _, _, rfl, hyM, hyN, hbody⟩,
    fun ⟨_, _, _, h, hyM, hyN, hbody⟩ ↦ h ▸ Alpha.lam hyM hyN hbody⟩

/-! ### Substitution Compatibility and Composition Lemmas -/

/-- Applying any substitution `σ` to alpha-convertible terms produces strictly equal results. -/
theorem Alpha.subst_right {C : Type u} {M N : Term C} (h : Alpha M N) (σ : Subst C) :
    M.subst σ = N.subst σ := by
  rw [← subst_iota_subst M σ, ← subst_iota_subst N σ, h.subst_iota_eq]

/-- Substitutions that are pointwise alpha-convertible on the free variables of `M` produce
alpha-convertible results when applied to `M`. -/
theorem Alpha.subst_congr_left {C : Type u} (M : Term C) {σ τ : Subst C}
    (hσ : ∀ x, Free x M → Alpha (σ x) (τ x)) : Alpha (M.subst σ) (M.subst τ) := by
  rw [alpha_iff_subst_iota_eq, subst_comp, subst_comp]
  exact subst_eq_of_agree fun x hx ↦ (hσ x hx).subst_iota_eq

/-- Multiple substitution respects alpha-conversion in both the subject term and the substitution
map on free variables. -/
theorem Alpha.subst_congr {C : Type u} {M N : Term C} {σ τ : Subst C}
    (hM : Alpha M N) (hσ : ∀ x, Free x M → Alpha (σ x) (τ x)) :
    Alpha (M.subst σ) (N.subst τ) := by
  rw [← hM.subst_right τ]
  exact Alpha.subst_congr_left M hσ

/-- Unary substitution respects alpha-conversion in both the subject term and the substituted
argument. -/
theorem Alpha.subst1_congr {C : Type u} {M M' N N' : Term C}
    (hM : Alpha M M') (hN : Alpha N N') (x : ℕ) :
    Alpha (M.subst1 N x) (M'.subst1 N' x) := by
  rw [Term.subst1_def, Term.subst1_def]
  apply hM.subst_congr
  intro y _
  by_cases hxy : x = y
  · subst hxy
    simp [hN]
  · rw [Subst.update_of_ne Subst.iota hxy, Subst.update_of_ne Subst.iota hxy]

/-- Composition law for multiple and unary substitution up to alpha-conversion: if `y` is fresh in
the restriction `(σ, lam x M)`, then renaming `x` to `y` during `σ` and subsequently substituting
`N` for `y` is alpha-convertible to updating `σ` at `x` with `N`. -/
theorem alpha_subst_subst1_of_freshRestr {C : Type u} {x y : ℕ} {σ : Subst C} {M N : Term C}
    (hy : FreshRestr y σ (.lam x M)) :
    Alpha ((M.subst (Subst.update σ x (.v y))).subst1 N y) (M.subst (Subst.update σ x N)) := by
  rw [Term.subst1_def, subst_comp]
  apply Alpha.subst_congr_left
  intro w hw
  by_cases hxw : x = w
  · subst hxw
    simpa using Alpha.refl N
  · rw [Subst.update_of_ne σ hxw, Subst.update_of_ne σ hxw]
    have hfresh : Fresh y (σ w) := hy w (Free.lam (Ne.symm hxw) hw)
    have heq : (σ w).subst (Subst.update Subst.iota y N) = (σ w).subst Subst.iota := by
      apply subst_eq_of_agree
      intro u hu
      have hyu : y ≠ u := fun heq ↦ (fresh_iff_not_free.mp hfresh) (heq ▸ hu)
      exact Subst.update_of_ne Subst.iota hyu N
    rw [heq]
    exact Alpha.subst_iota_left (σ w)

/-- Substituting `σ` into `lam x M` is alpha-convertible to choosing any binder `y` fresh in the
restriction `(σ, lam x M)` and substituting `Subst.update σ x (.v y)` into the body `M`. -/
theorem Alpha.lam_subst_comm {C : Type u} {x y : ℕ} {σ : Subst C} {M : Term C}
    (hy : FreshRestr y σ (.lam x M)) :
    Alpha ((Term.lam x M).subst σ) (.lam y (M.subst (Subst.update σ x (.v y)))) := by
  rw [Term.subst_lam]
  let z := chooseFresh σ (.lam x M)
  have hy_left : Fresh y (.lam z (M.subst (Subst.update σ x (.v z)))) := by
    rw [fresh_lam_iff]
    by_cases hyz : y = z
    · exact Or.inl hyz
    · refine Or.inr (fresh_subst_iff.mpr fun w hw ↦ ?_)
      by_cases hxw : x = w
      · subst hxw; simpa using hyz
      · rw [Subst.update_of_ne σ hxw]; exact hy w (Free.lam (Ne.symm hxw) hw)
  have hbody_left :
      Alpha ((M.subst (Subst.update σ x (.v z))).subst1 (.v y) z)
        (M.subst (Subst.update σ x (.v y))) :=
    alpha_subst_subst1_of_freshRestr (freshRestr_chooseFresh σ (.lam x M))
  have hbody_right :
      Alpha ((M.subst (Subst.update σ x (.v y))).subst1 (.v y) y)
        (M.subst (Subst.update σ x (.v y))) := by
    have hupd : Subst.update (Subst.iota : Subst C) y (.v y) = Subst.iota := by
      funext w
      by_cases hyw : y = w
      · subst hyw; simp
      · simp [Subst.update_of_ne Subst.iota hyw]
    rw [Term.subst1_def, hupd]
    exact Alpha.subst_iota_left _
  exact Alpha.lam hy_left (Fresh.lamEq y _) (hbody_left.trans hbody_right.symm)

/-- Beta-substitution commutation up to alpha-conversion: contracting a substituted beta redex
`((lam x M).subst σ) (N.subst σ)` yields a term alpha-convertible to `(M.subst1 N x).subst σ`. -/
theorem Alpha.subst_beta_comm {C : Type u} (x : ℕ) (M N : Term C) (σ : Subst C) :
    Alpha
      ((M.subst (Subst.update σ x (.v (chooseFresh σ (.lam x M))))).subst1
        (N.subst σ) (chooseFresh σ (.lam x M)))
      ((M.subst1 N x).subst σ) := by
  have hcomp : (M.subst1 N x).subst σ = M.subst (Subst.update σ x (N.subst σ)) := by
    rw [Term.subst1_def, subst_comp]
    congr 1; funext w
    by_cases hxw : x = w
    · subst hxw; simp
    · simp [Subst.update_of_ne Subst.iota hxw, Subst.update_of_ne σ hxw]
  rw [hcomp]
  exact alpha_subst_subst1_of_freshRestr (freshRestr_chooseFresh σ (.lam x M))

/-- Alpha-convertible abstractions yield strictly equal results when substituting the same term `N`
for their respective bound variables. -/
theorem Alpha.lam_inv_subst1 {C : Type u} {x x' : ℕ} {M M' : Term C}
    (h : Alpha (.lam x M) (.lam x' M')) (N : Term C) :
    M.subst1 N x = M'.subst1 N x' := by
  have heq := h.subst_iota_eq
  simp only [Term.subst_lam, Term.lam.injEq] at heq
  rcases heq with ⟨hchi, hbody⟩
  have hyM := chooseFresh_iota_fresh (.lam x M)
  have hyM' : Fresh (chooseFresh Subst.iota (.lam x M)) (.lam x' M') :=
    hchi ▸ chooseFresh_iota_fresh (.lam x' M')
  rw [← hchi] at hbody
  rw [← subst1_subst1_var_eq hyM, ← subst1_subst1_var_eq hyM']
  change (M.subst (Subst.update Subst.iota x (.v (chooseFresh Subst.iota (.lam x M))))).subst1 N _ =
    (M'.subst (Subst.update Subst.iota x' (.v (chooseFresh Subst.iota (.lam x M))))).subst1 N _
  rw [hbody]

/-- Substituting alpha-convertible arguments for the bound variables of alpha-convertible
abstractions produces alpha-convertible terms. -/
theorem Alpha.subst1_of_lam_alpha {C : Type u} {x x' : ℕ} {M M' N N' : Term C}
    (hlam : Alpha (.lam x M) (.lam x' M')) (hN : Alpha N N') :
    Alpha (M.subst1 N x) (M'.subst1 N' x') := by
  rw [hlam.lam_inv_subst1 N]
  exact (Alpha.refl M').subst1_congr hN x'

/-- Renaming the bound variable `x` of `lam x M` to any variable `y` fresh in `lam x M` yields an
alpha-convertible abstraction. -/
theorem Alpha.lam_renaming {C : Type u} {x y : ℕ} {M : Term C} (hy : Fresh y (.lam x M)) :
    Alpha (.lam x M) (.lam y (M.subst1 (.v y) x)) := by
  refine (Alpha.subst_iota (.lam x M)).trans ?_
  rw [Term.subst1_def]
  exact Alpha.lam_subst_comm (freshRestr_iota_iff.mpr hy)

/-- Lambda abstraction preserves alpha-conversion on its body. -/
theorem Alpha.lam_congr {C : Type u} (x : ℕ) {M N : Term C} (h : Alpha M N) :
    Alpha (.lam x M) (.lam x N) := by
  rw [alpha_iff_subst_iota_eq]
  have hchi : chooseFresh Subst.iota (.lam x M) = chooseFresh Subst.iota (.lam x N) :=
    chooseFresh_eq_of_free_fv_iff fun n ↦ by simp [h.free_iff]
  simp only [Term.subst_lam, hchi]
  congr 1
  exact h.subst_right _

/-! ### Non-Triviality Witnesses -/

/-- Alpha-conversion is strictly coarser than syntactic equality: there exist distinct lambda terms
that are alpha-convertible. -/
theorem exists_alpha_ne {C : Type u} : ∃ M N : Term C, Alpha M N ∧ M ≠ N :=
  ⟨.lam 0 (.v 0), .lam 1 (.v 1),
    Alpha.lam (y := 0) (by simp) (by simp) (by simp [Term.subst1_def]),
    by simp⟩

/-- Alpha-conversion is nontrivial: distinct free variables `v 0` and `v 1` are not
alpha-convertible. -/
theorem not_alpha_v_zero_one {C : Type u} : ¬ Alpha (.v 0 : Term C) (.v 1) := by
  simp

end Papers.arxiv_2303_13258
