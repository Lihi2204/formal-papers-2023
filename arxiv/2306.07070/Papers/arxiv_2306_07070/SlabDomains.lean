module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takiko Sasaki, Shu Takamatsu, Hiroyuki
   Takamura, "The lifespan of classical solutions of one dimensional wave equations with
   semilinear terms of the spatial derivative", arXiv:2306.07070 (v1),
   https://arxiv.org/abs/2306.07070, DOI: https://doi.org/10.3934/math.20231300. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.PDE.Wave.DAlembert

/-!
# Space-Time Domains, Compact Support, and Classical Solutions

Foundational space-time slab `slab T`, forward acoustic cone `waveCone R T`, compact-support
equivalences on $[-R, R]$, and the classical $C^2(\mathbb{R} \times [0, T])$ solution predicate
`IsClassicalSolution` for the 1D semilinear wave equation $u_{tt} - u_{xx} = |u_x|^p$ with
initial data $(\varepsilon f, \varepsilon g)$, formalized from Sections 1–2 of Takiko Sasaki,
Shu Takamatsu, and Hiroyuki Takamura, *The lifespan of classical solutions of one dimensional wave
equations with semilinear terms of the spatial derivative* (`arXiv:2306.07070v1`).

## Main declarations

- `slab`, `slab_def`, `mem_slab`, `isClosed_slab`, `closure_univ_prod_Ioo_eq_slab`,
  `uniqueDiffOn_slab`: the closed space-time slab $\mathbb{R} \times [0, T]$.
- `waveCone`, `waveCone_def`, `mem_waveCone`, `waveCone_subset_slab`,
  `waveCone_subset_Icc_prod`, `isClosed_waveCone`, `isCompact_waveCone`: the forward wave cone
  $\{(x, t) \in \mathbb{R} \times [0, T] : |x| \le t + R\}$.
- `tsupport_subset_abs_le_iff`, `hasCompactSupport_of_tsupport_subset_abs_le`,
  `tsupport_deriv_subset_abs_le`: compact-support characterizations in $[-R, R]$.
- `IsClassicalSolution`, `isClassicalSolution_def`, `isClassicalSolution_iff`,
  `IsClassicalSolution.contDiffOn`, `IsClassicalSolution.pde_eq`, `IsClassicalSolution.init_val`,
  `IsClassicalSolution.init_vel`, `IsClassicalSolution.comp_sub_space`: classical solution
  predicate and spatial translation invariance.

## Source correspondence

- `\label{initial_value_problem}` (eq. 1.1): `IsClassicalSolution`,
  `IsClassicalSolution.comp_sub_space`.
- `\label{supp_initial}`, `\label{support_sol}` (eqs. 2.1–2.2): `waveCone`,
  `tsupport_subset_abs_le_iff`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function Filter
open scoped Topology ContDiff

/-! ### 1. Space-time domains and compact-support helpers -/

section Domains

/-- The closed space-time slab $\mathbb{R} \times [0, T]$. -/
def slab (T : ℝ) : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Set.Icc 0 T

/-- Definitional unfolding of `slab`. -/
theorem slab_def (T : ℝ) : slab T = Set.univ ×ˢ Set.Icc 0 T :=
  rfl

/-- Membership characterization for `slab`. -/
@[simp, grind =]
theorem mem_slab {T : ℝ} {p : ℝ × ℝ} : p ∈ slab T ↔ p.2 ∈ Set.Icc 0 T := by
  simp [slab_def]

/-- The closed space-time slab $\mathbb{R} \times [0, T]$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_slab (T : ℝ) : IsClosed (slab T) :=
  isClosed_univ.prod isClosed_Icc

/-- For $T > 0$, the slab $\mathbb{R} \times [0, T]$ is the closure of the open strip
$\mathbb{R} \times (0, T)$. -/
theorem closure_univ_prod_Ioo_eq_slab {T : ℝ} (hT : 0 < T) :
    closure (Set.univ ×ˢ Set.Ioo 0 T) = slab T := by
  rw [closure_prod_eq, closure_univ, closure_Ioo hT.ne, slab_def]

/-- For $T > 0$, derivatives within $\mathbb{R} \times [0, T]$ are uniquely determined. -/
theorem uniqueDiffOn_slab {T : ℝ} (hT : 0 < T) : UniqueDiffOn ℝ (slab T) := by
  rw [slab_def]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)

/-- The forward wave cone $\{(x, t) \in \mathbb{R} \times [0, T] : |x| \le t + R\}$. -/
def waveCone (R T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ |p.1| ≤ p.2 + R}

/-- Definitional unfolding of `waveCone`. -/
theorem waveCone_def (R T : ℝ) :
    waveCone R T = {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ |p.1| ≤ p.2 + R} :=
  rfl

/-- Membership characterization for `waveCone`. -/
@[simp, grind =]
theorem mem_waveCone {R T : ℝ} {p : ℝ × ℝ} :
    p ∈ waveCone R T ↔ p.2 ∈ Set.Icc 0 T ∧ |p.1| ≤ p.2 + R :=
  Iff.rfl

/-- Every point of `waveCone R T` belongs to `slab T`. -/
theorem waveCone_subset_slab (R T : ℝ) : waveCone R T ⊆ slab T :=
  fun _ hp ↦ mem_slab.mpr hp.1

/-- The wave cone `waveCone R T` is contained in the rectangle
$[-(T + R), T + R] \times [0, T]$. -/
theorem waveCone_subset_Icc_prod (R T : ℝ) :
    waveCone R T ⊆ Set.Icc (-(T + R)) (T + R) ×ˢ Set.Icc 0 T :=
  fun _ hp ↦ ⟨abs_le.mp (hp.2.trans (by linarith [hp.1.2])), hp.1⟩

/-- The wave cone `waveCone R T` is closed in $\mathbb{R}^2$. -/
theorem isClosed_waveCone (R T : ℝ) : IsClosed (waveCone R T) :=
  (isClosed_Icc.preimage continuous_snd).inter
    (isClosed_le (continuous_abs.comp continuous_fst) (continuous_snd.add continuous_const))

/-- The wave cone `waveCone R T` is compact in $\mathbb{R}^2$. -/
theorem isCompact_waveCone (R T : ℝ) : IsCompact (waveCone R T) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_waveCone R T)
    (waveCone_subset_Icc_prod R T)

/-- Topological support of $f : \mathbb{R} \to \mathbb{R}$ lies in $\{x : |x| \le R\}$ if and only
if $f(x) = 0$ whenever $R < |x|$. -/
theorem tsupport_subset_abs_le_iff {f : ℝ → ℝ} {R : ℝ} :
    tsupport f ⊆ {x : ℝ | |x| ≤ R} ↔ ∀ x : ℝ, R < |x| → f x = 0 := by
  have hclosed : IsClosed {x : ℝ | |x| ≤ R} := isClosed_le continuous_abs continuous_const
  constructor
  · intro h x hx
    by_contra hfx
    exact hx.not_ge (h (subset_tsupport f hfx))
  · intro h
    refine closure_minimal (fun x hx ↦ ?_) hclosed
    by_contra hxR
    exact hx (h x (lt_of_not_ge hxR))

/-- If the topological support of $f : \mathbb{R} \to \mathbb{R}$ is contained in
$\{x : |x| \le R\}$, then $f$ has compact support. -/
theorem hasCompactSupport_of_tsupport_subset_abs_le {f : ℝ → ℝ} {R : ℝ}
    (hf : tsupport f ⊆ {x : ℝ | |x| ≤ R}) : HasCompactSupport f := by
  have hsub : tsupport f ⊆ Set.Icc (-R) R := fun x hx ↦ abs_le.mp (hf hx)
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport f).trans hsub)

/-- If the topological support of $f : \mathbb{R} \to \mathbb{R}$ lies in $\{x : |x| \le R\}$,
then the topological support of `deriv f` also lies in $\{x : |x| \le R\}$. -/
theorem tsupport_deriv_subset_abs_le {f : ℝ → ℝ} {R : ℝ}
    (hf : tsupport f ⊆ {x : ℝ | |x| ≤ R}) :
    tsupport (deriv f) ⊆ {x : ℝ | |x| ≤ R} := by
  rw [tsupport_subset_abs_le_iff] at hf ⊢
  intro x hx
  have hopen : IsOpen {y : ℝ | R < |y|} := isOpen_lt continuous_const continuous_abs
  have hev : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hf y hy
  simpa using hev.deriv_eq

end Domains

/-! ### 2. Classical solutions of the Cauchy problem -/

section ClassicalSolution

/-- A function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a classical solution of the
initial value problem $u_{tt} - u_{xx} = |u_x|^p$ on $\mathbb{R} \times [0, T]$ with initial data
$(\varepsilon f, \varepsilon g)$ if $u \in C^2(\mathbb{R} \times [0, T])$, the PDE holds on
$\mathbb{R} \times (0, T)$, $u(x, 0) = \varepsilon f(x)$, and
$\partial_t^{[0, T]} u(x, 0) = \varepsilon g(x)$ for all $x \in \mathbb{R}$. -/
def IsClassicalSolution (f g : ℝ → ℝ) (p ε T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) (slab T) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
      deriv (fun s ↦ deriv (fun r ↦ u x r) s) t - deriv (deriv (fun y ↦ u y t)) x =
        |deriv (fun y ↦ u y t) x| ^ p) ∧
    (∀ x : ℝ, u x 0 = ε * f x) ∧
    (∀ x : ℝ, derivWithin (fun t ↦ u x t) (Set.Icc 0 T) 0 = ε * g x)

/-- Definitional equivalence for `IsClassicalSolution`. -/
theorem isClassicalSolution_def (f g : ℝ → ℝ) (p ε T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalSolution f g p ε T u ↔
      ContDiffOn ℝ 2 (Function.uncurry u) (slab T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
          deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
              deriv (deriv (fun y ↦ u y t)) x =
            |deriv (fun y ↦ u y t) x| ^ p) ∧
        (∀ x : ℝ, u x 0 = ε * f x) ∧
        (∀ x : ℝ, derivWithin (fun t ↦ u x t) (Set.Icc 0 T) 0 = ε * g x) :=
  Iff.rfl

/-- Unfolding lemma for `IsClassicalSolution`. -/
@[simp, grind =]
theorem isClassicalSolution_iff {f g : ℝ → ℝ} {p ε T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsClassicalSolution f g p ε T u ↔
      ContDiffOn ℝ 2 (Function.uncurry u) (slab T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
          deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
              deriv (deriv (fun y ↦ u y t)) x =
            |deriv (fun y ↦ u y t) x| ^ p) ∧
        (∀ x : ℝ, u x 0 = ε * f x) ∧
        (∀ x : ℝ, derivWithin (fun t ↦ u x t) (Set.Icc 0 T) 0 = ε * g x) :=
  Iff.rfl

/-- A classical solution has $C^2$ regularity on `slab T`. -/
theorem IsClassicalSolution.contDiffOn {f g : ℝ → ℝ} {p ε T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution f g p ε T u) :
    ContDiffOn ℝ 2 (Function.uncurry u) (slab T) :=
  hu.1

/-- A classical solution satisfies $u_{tt} - u_{xx} = |u_x|^p$ at every interior point
$(x, t) \in \mathbb{R} \times (0, T)$. -/
theorem IsClassicalSolution.pde_eq {f g : ℝ → ℝ} {p ε T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution f g p ε T u) {x t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    deriv (fun s ↦ deriv (fun r ↦ u x r) s) t - deriv (deriv (fun y ↦ u y t)) x =
      |deriv (fun y ↦ u y t) x| ^ p :=
  hu.2.1 x t ht

/-- A classical solution satisfies the initial displacement condition
$u(x, 0) = \varepsilon f(x)$. -/
theorem IsClassicalSolution.init_val {f g : ℝ → ℝ} {p ε T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution f g p ε T u) (x : ℝ) :
    u x 0 = ε * f x :=
  hu.2.2.1 x

/-- A classical solution satisfies the initial velocity condition
$\partial_t^{[0, T]} u(x, 0) = \varepsilon g(x)$. -/
theorem IsClassicalSolution.init_vel {f g : ℝ → ℝ} {p ε T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution f g p ε T u) (x : ℝ) :
    derivWithin (fun t ↦ u x t) (Set.Icc 0 T) 0 = ε * g x :=
  hu.2.2.2 x

/-- Spatial translation invariance of classical solutions: if `u` solves the Cauchy problem with
initial data `(f, g)`, then `(x, t) ↦ u (x - a) t` solves it with translated initial data. -/
theorem IsClassicalSolution.comp_sub_space {f g : ℝ → ℝ} {p ε T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution f g p ε T u) (a : ℝ) :
    IsClassicalSolution (fun x ↦ f (x - a)) (fun x ↦ g (x - a)) p ε T
      (fun x t ↦ u (x - a) t) := by
  refine ⟨?_, ?_, fun x ↦ hu.init_val (x - a), fun x ↦ hu.init_vel (x - a)⟩
  · have hshift : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.1 - a, q.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    exact hu.contDiffOn.comp hshift.contDiffOn fun q hq ↦ mem_slab.mpr (mem_slab.mp hq)
  · intro x t ht
    have h1 : ∀ y : ℝ, deriv (fun z ↦ u (z - a) t) y = deriv (fun z ↦ u z t) (y - a) := fun y ↦
      deriv_comp_sub_const (fun z ↦ u z t) a y
    have h2 : deriv (deriv fun z ↦ u (z - a) t) x = deriv (deriv fun z ↦ u z t) (x - a) := by
      rw [show (deriv fun z ↦ u (z - a) t) = fun y ↦ deriv (fun z ↦ u z t) (y - a) from
          funext h1]
      exact deriv_comp_sub_const (deriv fun z ↦ u z t) a x
    rw [h1 x, h2]
    exact hu.pde_eq ht

end ClassicalSolution

end Papers.arxiv_2306_07070
