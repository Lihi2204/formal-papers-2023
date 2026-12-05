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

public import Mathlib.Data.Finset.Max

/-!
# Nominal $\lambda$-Calculus with Explicit Substitutions: Syntax, Swapping, and Size Induction

This module formalizes the syntax, term size, free variables, atom swapping, and size-based
induction principle for nominal $\lambda$-terms extended with a generic explicit substitution
operator, following Section 2 of Maria J. D. Lima and Flávio L. C. de Moura,
*A Formalized Extension of the Substitution Lemma in Coq* (`arXiv:2309.13801`).

## Main declarations

- `Papers.arxiv_2309_13801.Atom`: countably infinite type of structureless variable names with
  decidable equality (`ℕ`), equipped with canonical fresh-atom choice
  `Papers.arxiv_2309_13801.freshAtom`.
- `Papers.arxiv_2309_13801.vswap`: transposition swapping two atoms in an atom, with `vswap_id`,
  `vswap_symmetric`, `vswap_involutive`, `vswap_left`, `vswap_right`, `vswap_of_ne`, `vswap_neq`,
  and `vswap_equivariance`.
- `Papers.arxiv_2309_13801.Term`: inductive grammar
  $t ::= x \mid \lambda_x. t \mid t_1\, t_2 \mid [x := t_2] t_1$ of nominal $\lambda$-expressions
  with an explicit substitution operator (`n_sexp`).
- `Papers.arxiv_2309_13801.Term.size`: syntactic size $|t|$ of a term (`size`).
- `Papers.arxiv_2309_13801.Term.fv`: finite set of free variables of a term (`fv_nom`).
- `Papers.arxiv_2309_13801.Term.swap`: transposition action $(x\ y)\,t$ on terms (`swap`), together
  with `swap_id`, `swap_size_eq`, `swap_symmetric`, `swap_involutive`, `shuffle_swap`,
  `swap_equivariance`, `fv_nom_swap`, `notin_fv_nom_equivariance`, and
  `notin_fv_nom_remove_swap`.
- `Papers.arxiv_2309_13801.Term.induction`: customized induction principle based on term size
  allowing arbitrary swaps of equal-sized subterms (`n_sexp_induction`).

## Source correspondence

Corresponds to Section 2 of `mourafrom2023.tex` (`lines 66–314`):
- `vswap` (`line 119`): `Papers.arxiv_2309_13801.vswap`
- `vswap_id` (`line 126`): `Papers.arxiv_2309_13801.vswap_id`
- `n_sexp` (`lines 152–160`): `Papers.arxiv_2309_13801.Term`
- `size` (`lines 167–179`): `Papers.arxiv_2309_13801.Term.size`
- `fv_nom` (`lines 182–194`): `Papers.arxiv_2309_13801.Term.fv`
- `swap` (`lines 212–224`): `Papers.arxiv_2309_13801.Term.swap`
- `swap_neq` (`line 232`): `Papers.arxiv_2309_13801.vswap_neq`
- `swap_size_eq` (`line 235`): `Papers.arxiv_2309_13801.Term.swap_size_eq`
- `swap_symmetric` (`line 239`): `Papers.arxiv_2309_13801.Term.swap_symmetric`
- `swap_involutive` (`line 243`): `Papers.arxiv_2309_13801.Term.swap_involutive`
- `shuffle_swap` (`line 246`): `Papers.arxiv_2309_13801.Term.shuffle_swap`
- `swap_equivariance` (`line 250`): `Papers.arxiv_2309_13801.Term.swap_equivariance`
- `fv_nom_swap` (`line 253`): `Papers.arxiv_2309_13801.Term.fv_nom_swap`
- `n_sexp_induction` (`lines 274–280`): `Papers.arxiv_2309_13801.Term.induction`
- `notin_fv_nom_equivariance` (`line 296`): `Papers.arxiv_2309_13801.Term.notin_fv_nom_equivariance`
- `notin_fv_nom_remove_swap` (`line 311`): `Papers.arxiv_2309_13801.Term.notin_fv_nom_remove_swap`
-/

@[expose] public section

namespace Papers.arxiv_2309_13801

/-- Countably infinite type of nominal variable names (atoms) with decidable equality. -/
abbrev Atom : Type := ℕ

/-- Canonical fresh atom outside a finite set `s : Finset Atom`, defined as
$1 + \max(s)$ when $s$ is nonempty and $0$ when $s$ is empty.
Because `Finset` in Lean has extensional equality (`Finset.ext`), equal finite sets always yield
the exact same fresh atom without requiring any extra axiom. -/
def freshAtom (s : Finset Atom) : Atom :=
  if h : s.Nonempty then s.max' h + 1 else 0

lemma freshAtom_def (s : Finset Atom) :
    freshAtom s = if h : s.Nonempty then s.max' h + 1 else 0 := rfl

/-- The canonical fresh atom `freshAtom s` does not belong to `s`. -/
@[simp]
lemma freshAtom_not_mem (s : Finset Atom) : freshAtom s ∉ s := by
  rw [freshAtom_def]
  split_ifs with h
  · intro hmem
    have hle : s.max' h + 1 ≤ s.max' h := Finset.le_max' s (s.max' h + 1) hmem
    exact Nat.not_succ_le_self (s.max' h) hle
  · intro hmem
    exact h ⟨0, hmem⟩

/-- Name-swapping on atoms: $\vswap{x}{y}{z}$ maps $x$ to $y$, $y$ to $x$, and fixes all other
atoms. -/
def vswap (x y z : Atom) : Atom :=
  if z = x then y else if z = y then x else z

lemma vswap_def (x y z : Atom) :
    vswap x y z = if z = x then y else if z = y then x else z := rfl

/-- Swapping an atom with itself is the identity (`vswap_id`). -/
@[simp, grind =]
theorem vswap_id (x y : Atom) : vswap x x y = y := by
  simp only [vswap_def]
  split_ifs with h <;> simp_all

/-- Swapping `x` and `y` applied to `x` returns `y`. -/
@[simp, grind =]
lemma vswap_left (x y : Atom) : vswap x y x = y := by
  simp [vswap_def]

/-- Swapping `x` and `y` applied to `y` returns `x`. -/
@[simp, grind =]
lemma vswap_right (x y : Atom) : vswap x y y = x := by
  simp only [vswap_def]
  split_ifs with h <;> simp_all

/-- Swapping `x` and `y` fixes any atom distinct from both `x` and `y`. -/
lemma vswap_of_ne {x y z : Atom} (hzx : z ≠ x) (hzy : z ≠ y) : vswap x y z = z := by
  simp [vswap_def, hzx, hzy]

/-- Atom swapping is symmetric in its two swapped names. -/
lemma vswap_symmetric (x y z : Atom) : vswap x y z = vswap y x z := by
  simp only [vswap_def]
  split_ifs <;> simp_all

/-- Atom swapping is involutive. -/
@[simp, grind =]
lemma vswap_involutive (x y z : Atom) : vswap x y (vswap x y z) = z := by
  simp only [vswap_def]
  split_ifs <;> simp_all

/-- Atom swapping is injective (`swap_neq`). -/
theorem vswap_neq {x y z w : Atom} (h : z ≠ w) : vswap x y z ≠ vswap x y w := by
  intro heq
  apply h
  have := congrArg (vswap x y) heq
  simpa using this

/-- Atom swapping is bijective, characterized by equality equivalence. -/
@[simp]
lemma vswap_eq_iff (x y z w : Atom) : vswap x y z = vswap x y w ↔ z = w :=
  ⟨fun h ↦ by
    have := congrArg (vswap x y) h
    simpa using this,
   fun h ↦ h ▸ rfl⟩

/-- Left cancellation for atom swapping. -/
lemma vswap_eq_iff_eq_vswap (x y z w : Atom) : vswap x y z = w ↔ z = vswap x y w := by
  constructor
  · intro h
    rw [← h, vswap_involutive]
  · intro h
    rw [h, vswap_involutive]

/-- Shuffling two adjacent atom swaps sharing a variable. -/
lemma vswap_shuffle {w y z : Atom} (hwz : w ≠ z) (hyz : y ≠ z) (a : Atom) :
    vswap w y (vswap y z a) = vswap w z (vswap w y a) := by
  simp only [vswap_def]
  split_ifs <;> simp_all

/-- Conjugation equivariance of atom swapping. -/
lemma vswap_equivariance (x y z w a : Atom) :
    vswap x y (vswap z w a) = vswap (vswap x y z) (vswap x y w) (vswap x y a) := by
  simp only [vswap_def]
  split_ifs <;> simp_all

/-- Nominal $\lambda$-terms extended with a generic explicit substitution operator (`n_sexp`):
$t ::= x \mid \lambda_x. t \mid t_1\, t_2 \mid [x := t_2] t_1$. -/
inductive Term : Type
  /-- Variable $x$. -/
  | var (x : Atom) : Term
  /-- Abstraction $\lambda_x. t$. -/
  | abs (x : Atom) (t : Term) : Term
  /-- Application $t_1\, t_2$. -/
  | app (t1 : Term) (t2 : Term) : Term
  /-- Explicit substitution $[x := t_2] t_1$. -/
  | sub (t1 : Term) (x : Atom) (t2 : Term) : Term
  deriving DecidableEq

namespace Term

/-- Syntactic size $|t|$ of a nominal $\lambda$-term with explicit substitutions (`size`). -/
def size : Term → ℕ
  | var _ => 1
  | abs _ t => 1 + t.size
  | app t1 t2 => 1 + t1.size + t2.size
  | sub t1 _ t2 => 1 + t1.size + t2.size

@[simp, grind =]
lemma size_var (x : Atom) : (var x).size = 1 := rfl

@[simp, grind =]
lemma size_abs (x : Atom) (t : Term) : (abs x t).size = 1 + t.size := rfl

@[simp, grind =]
lemma size_app (t1 t2 : Term) : (app t1 t2).size = 1 + t1.size + t2.size := rfl

@[simp, grind =]
lemma size_sub (t1 : Term) (x : Atom) (t2 : Term) :
    (sub t1 x t2).size = 1 + t1.size + t2.size := rfl

/-- Every term has strictly positive size. -/
lemma size_pos (t : Term) : 0 < t.size := by
  cases t <;> simp only [size] <;> omega

/-- Finite set of free variables of a nominal $\lambda$-term with explicit substitutions
(`fv_nom`). In $[x := t_2] t_1$, the atom $x$ binds in $t_1$ but not in $t_2$. -/
def fv : Term → Finset Atom
  | var x => {x}
  | abs x t1 => t1.fv.erase x
  | app t1 t2 => t1.fv ∪ t2.fv
  | sub t1 x t2 => t1.fv.erase x ∪ t2.fv

@[simp, grind =]
lemma fv_var (x : Atom) : (var x).fv = {x} := rfl

@[simp, grind =]
lemma fv_abs (x : Atom) (t1 : Term) : (abs x t1).fv = t1.fv.erase x := rfl

@[simp, grind =]
lemma fv_app (t1 t2 : Term) : (app t1 t2).fv = t1.fv ∪ t2.fv := rfl

@[simp, grind =]
lemma fv_sub (t1 : Term) (x : Atom) (t2 : Term) :
    (sub t1 x t2).fv = t1.fv.erase x ∪ t2.fv := rfl

/-- Action of an atom transposition $(x\ y)$ on nominal $\lambda$-terms with explicit
substitutions (`swap`). -/
def swap (x y : Atom) : Term → Term
  | var z => var (vswap x y z)
  | abs z t1 => abs (vswap x y z) (swap x y t1)
  | app t1 t2 => app (swap x y t1) (swap x y t2)
  | sub t1 z t2 => sub (swap x y t1) (vswap x y z) (swap x y t2)

@[simp, grind =]
lemma swap_var (x y z : Atom) : swap x y (var z) = var (vswap x y z) := rfl

@[simp, grind =]
lemma swap_abs (x y z : Atom) (t1 : Term) :
    swap x y (abs z t1) = abs (vswap x y z) (swap x y t1) := rfl

@[simp, grind =]
lemma swap_app (x y : Atom) (t1 t2 : Term) :
    swap x y (app t1 t2) = app (swap x y t1) (swap x y t2) := rfl

@[simp, grind =]
lemma swap_sub (x y : Atom) (t1 : Term) (z : Atom) (t2 : Term) :
    swap x y (sub t1 z t2) = sub (swap x y t1) (vswap x y z) (swap x y t2) := rfl

/-- Swapping an atom with itself fixes every term. -/
@[simp, grind =]
theorem swap_id (x : Atom) (t : Term) : swap x x t = t := by
  induction t with
  | var z => simp
  | abs z t1 ih => simp [ih]
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | sub t1 z t2 ih1 ih2 => simp [ih1, ih2]

/-- Swapping preserves term size (`swap_size_eq`). -/
@[simp, grind =]
theorem swap_size_eq (x y : Atom) (t : Term) : (swap x y t).size = t.size := by
  induction t with
  | var z => rfl
  | abs z t1 ih => simp [ih]
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | sub t1 z t2 ih1 ih2 => simp [ih1, ih2]

/-- Swapping on terms is symmetric in the two swapped atoms (`swap_symmetric`). -/
theorem swap_symmetric (t : Term) (x y : Atom) : swap x y t = swap y x t := by
  induction t with
  | var z => simp [vswap_symmetric]
  | abs z t1 ih => simp [vswap_symmetric, ih]
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | sub t1 z t2 ih1 ih2 => simp [vswap_symmetric, ih1, ih2]

/-- Swapping on terms is involutive (`swap_involutive`). -/
@[simp, grind =]
theorem swap_involutive (t : Term) (x y : Atom) : swap x y (swap x y t) = t := by
  induction t with
  | var z => simp
  | abs z t1 ih => simp [ih]
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | sub t1 z t2 ih1 ih2 => simp [ih1, ih2]

/-- Shuffling two adjacent term swaps sharing a variable (`shuffle_swap`). -/
theorem shuffle_swap {w y z : Atom} (t : Term) (hwz : w ≠ z) (hyz : y ≠ z) :
    swap w y (swap y z t) = swap w z (swap w y t) := by
  induction t with
  | var a => simp [vswap_shuffle hwz hyz]
  | abs a t1 ih => simp [vswap_shuffle hwz hyz, ih]
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | sub t1 a t2 ih1 ih2 => simp [vswap_shuffle hwz hyz, ih1, ih2]

/-- Equivariance of term swapping under conjugation (`swap_equivariance`). -/
theorem swap_equivariance (t : Term) (x y z w : Atom) :
    swap x y (swap z w t) = swap (vswap x y z) (vswap x y w) (swap x y t) := by
  induction t with
  | var a =>
    simp only [swap_var]
    rw [vswap_equivariance]
  | abs a t1 ih =>
    simp only [swap_abs]
    rw [vswap_equivariance, ih]
  | app t1 t2 ih1 ih2 => simp [ih1, ih2]
  | sub t1 a t2 ih1 ih2 =>
    simp only [swap_sub]
    rw [vswap_equivariance, ih1, ih2]

/-- Strong induction principle on terms by syntactic size. -/
theorem size_induction {P : Term → Prop}
    (h : ∀ t : Term, (∀ t' : Term, t'.size < t.size → P t') → P t) :
    ∀ t : Term, P t := by
  intro t
  have haux : ∀ n : ℕ, ∀ u : Term, u.size ≤ n → P u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      exact absurd hu (Nat.not_le_of_gt u.size_pos)
    | succ n ih =>
      intro u hu
      apply h
      intro u' hu'
      exact ih u' (by omega)
  exact haux t.size t le_rfl

/-- Customized size-based induction principle for nominal $\lambda$-terms with explicit
substitutions (`n_sexp_induction`). In the abstraction and explicit substitution cases, the
induction hypothesis applies to any swap of any term having the same size as the bound body. -/
theorem induction {P : Term → Prop}
    (hvar : ∀ x : Atom, P (var x))
    (habs : ∀ (t1 : Term) (z : Atom),
      (∀ (t2 : Term) (x y : Atom), t2.size = t1.size → P (swap x y t2)) → P (abs z t1))
    (happ : ∀ t1 t2 : Term, P t1 → P t2 → P (app t1 t2))
    (hsub : ∀ (t1 t3 : Term) (z : Atom),
      P t3 →
      (∀ (t2 : Term) (x y : Atom), t2.size = t1.size → P (swap x y t2)) →
      P (sub t1 z t3)) :
    ∀ t : Term, P t := by
  refine size_induction (fun t ih ↦ ?_)
  cases t with
  | var x => exact hvar x
  | abs z t1 =>
    refine habs t1 z (fun t2 x y hsz ↦ ih (swap x y t2) ?_)
    simp [hsz]
  | app t1 t2 =>
    refine happ t1 t2 (ih t1 ?_) (ih t2 ?_)
    · simp only [size_app]; omega
    · simp only [size_app]; omega
  | sub t1 z t3 =>
    refine hsub t1 t3 z (ih t3 ?_) (fun t2 x y hsz ↦ ih (swap x y t2) ?_)
    · simp only [size_sub]; omega
    · simp only [swap_size_eq, size_sub, hsz]; omega

/-- Membership in the free-variable set is equivariant under swapping:
$\vswap{x}{y}{a} \in \mathrm{fv}((x\ y)\,t) \iff a \in \mathrm{fv}(t)$. -/
@[simp]
lemma vswap_mem_fv_swap_iff (t : Term) (a x y : Atom) :
    vswap x y a ∈ (swap x y t).fv ↔ a ∈ t.fv := by
  induction t with
  | var z => simp [vswap_eq_iff]
  | abs z t1 ih =>
    simp only [swap_abs, fv_abs, Finset.mem_erase, ne_eq, vswap_eq_iff, ih]
  | app t1 t2 ih1 ih2 =>
    simp only [swap_app, fv_app, Finset.mem_union, ih1, ih2]
  | sub t1 z t2 ih1 ih2 =>
    simp only [swap_sub, fv_sub, Finset.mem_union, Finset.mem_erase, ne_eq, vswap_eq_iff, ih1, ih2]

/-- Characterization of free variables of a swapped term:
$a \in \mathrm{fv}((x\ y)\,t) \iff \vswap{x}{y}{a} \in \mathrm{fv}(t)$. -/
lemma mem_fv_swap_iff (t : Term) (a x y : Atom) :
    a ∈ (swap x y t).fv ↔ vswap x y a ∈ t.fv := by
  have h := vswap_mem_fv_swap_iff t (vswap x y a) x y
  simpa using h

/-- Non-membership in free variables is equivariant under swapping
(`notin_fv_nom_equivariance`). -/
theorem notin_fv_nom_equivariance (t : Term) (x' x y : Atom) (h : x' ∉ t.fv) :
    vswap x y x' ∉ (swap x y t).fv := by
  rwa [vswap_mem_fv_swap_iff]

/-- Converse equivariance of non-membership in free variables (`notin_fv_nom_remove_swap`). -/
theorem notin_fv_nom_remove_swap (t : Term) (x' x y : Atom)
    (h : vswap x y x' ∉ (swap x y t).fv) : x' ∉ t.fv := by
  rwa [vswap_mem_fv_swap_iff] at h

/-- If $z \notin \mathrm{fv}(t)$ then $y \notin \mathrm{fv}((y\ z)\,t)$ (`fv_nom_swap`). -/
theorem fv_nom_swap (z y : Atom) (t : Term) (h : z ∉ t.fv) :
    y ∉ (swap y z t).fv := by
  have := notin_fv_nom_equivariance t z y z h
  simpa using this

/-- If neither $x$ nor $y$ is free in $t$, then swapping $x$ and $y$ leaves $\mathrm{fv}(t)$
unchanged. -/
lemma fv_swap_of_not_mem (t : Term) {x y : Atom} (hx : x ∉ t.fv) (hy : y ∉ t.fv) :
    (swap x y t).fv = t.fv := by
  ext a
  rw [mem_fv_swap_iff]
  by_cases hax : a = x
  · subst hax
    simp [hx, hy]
  · by_cases hay : a = y
    · subst hay
      simp [hx, hy]
    · rw [vswap_of_ne hax hay]

end Term

end Papers.arxiv_2309_13801
