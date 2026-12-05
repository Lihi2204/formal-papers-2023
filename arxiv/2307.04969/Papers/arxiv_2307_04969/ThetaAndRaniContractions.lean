module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 7", arXiv:2307.04969, https://arxiv.org/abs/2307.04969v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2307_04969.DigitalMetricSpaces

import Mathlib.Tactic.Ring

/-!
# $\theta$-Contractions and Dominated Commuting Contractions

This module formalizes Sections 6 and 7 of Laurence Boxer, *Remarks on Fixed Point Assertions in
Digital Topology, 7* (`arXiv:2307.04969`), analyzing digital $\theta$-contractions
(`\cite{GuptaEtAl}`) and commuting dominated contractions (`\cite{Rani}`).

## Main declarations

- **Section 6 (`\cite{GuptaEtAl}`)**:
  - `Papers.arxiv_2307_04969.IsGuptaTheta`, `Papers.arxiv_2307_04969.IsThetaContraction`,
    `Papers.arxiv_2307_04969.GuptaAssertion31`,
    `Papers.arxiv_2307_04969.IsThetaContraction.isConst_of_shortestPath`,
    `Papers.arxiv_2307_04969.IsThetaContraction.isConst_of_lp`: digital $\theta$-contractions
    and constancy on connected digital metric spaces (Definition 6.1, Assertion 6.2,
    Proposition 6.3).
- **Section 7 (`\cite{Rani}`)**:
  - `Papers.arxiv_2307_04969.RaniAssertion31`,
    `Papers.arxiv_2307_04969.IsUniformlyDiscrete.existsUnique_commonFixedPt_of_commute`,
    `Papers.arxiv_2307_04969.isConst_of_dominated_shortestPath_cont`,
    `Papers.arxiv_2307_04969.isConst_of_dominated_lp_cont`: common fixed points for
    commuting dominated contractions on uniformly discrete spaces and constancy under digital
    continuity (Assertion 7.1, Theorem 7.2 `\label{betterRani3.1}`, Proposition 7.3).

## Source correspondence

- `main.tex` (`arXiv:2307.04969`, Sections 6–7):
  - Section 6 (lines 1015–1094): `IsGuptaTheta`, `IsThetaContraction`, `GuptaAssertion31`,
    Proposition 6.3.
  - Section 7 (lines 1098–1237): `RaniAssertion31`, Theorem 7.2,
    Proposition 7.3.

## Formalization Notes

None in Sections 6–7.
-/

@[expose] public section

namespace Papers.arxiv_2307_04969

section ThetaContractions

/-- A function $\theta : \mathbb{R} \to \mathbb{R}$ belongs to the comparison family $\Theta$
of `\cite{GuptaEtAl}` (Section 6, lines 1015–1024) if $\theta$ maps $[0, \infty)$ into
$[0, \infty)$, is increasing on $[0, \infty)$, $\theta(0) = 0$, and $0 < \theta(t) < \sqrt{t}$
for all $t > 0$. -/
def IsGuptaTheta (θ : ℝ → ℝ) : Prop :=
  Set.MapsTo θ (Set.Ici 0) (Set.Ici 0) ∧
  MonotoneOn θ (Set.Ici 0) ∧
  θ 0 = 0 ∧
  ∀ t : ℝ, 0 < t → 0 < θ t ∧ θ t < Real.sqrt t

/-- A self-map $T : X \to X$ on a metric space $(X, d)$ is a *digital $\theta$-contraction*
(Definition 6.1, `\cite{GuptaEtAl}`) if $\theta \in \Theta$ and $d(Tx, Ty) \le \theta(d(x, y))$
for all $x, y \in X$. -/
def IsThetaContraction {X : Type*} [MetricSpace X] (θ : ℝ → ℝ) (T : X → X) : Prop :=
  IsGuptaTheta θ ∧ ∀ x y : X, dist (T x) (T y) ≤ θ (dist x y)

/-- Statement of Assertion 6.2 (`\label{GuptaAssert}`, Theorem 3.1 of `\cite{GuptaEtAl}`). -/
def GuptaAssertion31 {X : Type*} [MetricSpace X] (θ : ℝ → ℝ) (T : X → X) : Prop :=
  IsThetaContraction θ T → ∃! x : X, T x = x

/-- Proposition 6.3 (shortest-path case): On a connected digital metric space $(X, d, \kappa)$
with the shortest-path metric $d$, every $\theta$-contraction $T : X \to X$ is constant. -/
theorem IsThetaContraction.isConst_of_shortestPath {X : Type*} {G : SimpleGraph X}
    (hG : G.Connected) {θ : ℝ → ℝ} {T : X → X}
    (hT : @IsThetaContraction X (shortestPathMetricSpace hG) θ T) (a b : X) :
    T a = T b := by
  refine const_of_strictly_bounded_by_shortestPath_cont hG (g := id) ?_
    (isDigitallyContinuous_id G) a b
  intro x y hne
  have h1 : (1 : ℝ) ≤ (G.dist x y : ℝ) := one_le_shortestPath_dist_of_ne hG hne
  have hpos : (0 : ℝ) < (G.dist x y : ℝ) := lt_of_lt_of_le zero_lt_one h1
  have hle : (G.dist (T x) (T y) : ℝ) ≤ θ (G.dist x y : ℝ) := hT.2 x y
  have hlt : θ (G.dist x y : ℝ) < Real.sqrt (G.dist x y : ℝ) :=
    (hT.1.2.2.2 (G.dist x y : ℝ) hpos).2
  have hsqrt : Real.sqrt (G.dist x y : ℝ) ≤ (G.dist x y : ℝ) := by
    calc Real.sqrt (G.dist x y : ℝ)
        ≤ Real.sqrt ((G.dist x y : ℝ) * (G.dist x y : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (G.dist x y : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)
  exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt hsqrt)

/-- Proposition 6.3 ($\ell_p$ metric with $c_1$-adjacency case): On a $c_1$-connected subset
$X \subseteq \mathbb{Z}^n$ with an $\ell_p$ metric ($p > 0$), every $\theta$-contraction
$T : X \to X$ is constant. -/
theorem IsThetaContraction.isConst_of_lp {n : ℕ} {X : Set (Fin n → ℤ)}
    (hconn : IsDigitalConnected ((cuGraph n 1).induce X)) {p : ℝ} (hp : 0 < p)
    {θ : ℝ → ℝ} {T : X → X} (hθ : IsGuptaTheta θ)
    (hT : ∀ x y : X, lpDist p (T x).1 (T y).1 ≤ θ (lpDist p x.1 y.1))
    (a b : X) : T a = T b := by
  refine const_of_strictly_bounded_by_lp_cont hconn hp (g := id) ?_
    (isDigitallyContinuous_id _) a b
  intro x y hne
  have hval : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
  have h1 : 1 ≤ lpDist p x.1 y.1 := one_le_lpDist_of_ne hp hval
  have hpos : 0 < lpDist p x.1 y.1 := lt_of_lt_of_le zero_lt_one h1
  have hle : lpDist p (T x).1 (T y).1 ≤ θ (lpDist p x.1 y.1) := hT x y
  have hlt : θ (lpDist p x.1 y.1) < Real.sqrt (lpDist p x.1 y.1) :=
    (hθ.2.2.2 _ hpos).2
  have hsqrt : Real.sqrt (lpDist p x.1 y.1) ≤ lpDist p x.1 y.1 := by
    calc Real.sqrt (lpDist p x.1 y.1)
        ≤ Real.sqrt (lpDist p x.1 y.1 * lpDist p x.1 y.1) := Real.sqrt_le_sqrt (by nlinarith)
      _ = lpDist p x.1 y.1 := Real.sqrt_mul_self (lpDist_nonneg p _ _)
  exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt hsqrt)

end ThetaContractions

section RaniContractions

/-- Statement of Assertion 7.1 (`\label{Rani3.1}`, Theorem 3.1 of `\cite{Rani}`). -/
def RaniAssertion31 {X : Type*} [MetricSpace X] (f g : X → X) : Prop :=
  CompleteSpace X →
  Set.range f ⊆ Set.range g →
  Continuous g →
  (∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ q * dist (g x) (g y)) →
  Function.Commute f g →
  ∃! z : X, f z = z ∧ g z = z

/-- Theorem 7.2: Let $(X, d)$ be a nonempty uniformly discrete metric
space and let $f, g : X \to X$ satisfy $f(X) \subseteq g(X)$, $d(fx, fy) \le q\, d(gx, gy)$ for
some $0 < q < 1$ and all $x, y \in X$, and $f \circ g = g \circ f$. Then $f$ and $g$ have a
unique common fixed point in $X$. -/
theorem IsUniformlyDiscrete.existsUnique_commonFixedPt_of_commute
    {X : Type*} [MetricSpace X] [Nonempty X] (hud : IsUniformlyDiscrete X)
    {f g : X → X} (hrange : Set.range f ⊆ Set.range g)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hcontr : ∀ x y : X, dist (f x) (f y) ≤ q * dist (g x) (g y))
    (hcomm : Function.Commute f g) :
    ∃! z : X, f z = z ∧ g z = z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  choose φ hφ using fun x : X ↦ hrange ⟨x, rfl⟩
  let seq : ℕ → X := Nat.rec x₀ (fun _ prev ↦ φ prev)
  have hseq_succ : ∀ n : ℕ, g (seq (n + 1)) = f (seq n) := fun n ↦ hφ (seq n)
  have hstep_bound : ∀ n : ℕ,
      dist (f (seq n)) (f (seq (n + 1))) ≤ q ^ n * dist (f (seq 0)) (f (seq 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (f (seq (n + 1))) (f (seq (n + 2)))
          ≤ q * dist (g (seq (n + 1))) (g (seq (n + 2))) := hcontr _ _
        _ = q * dist (f (seq n)) (f (seq (n + 1))) := by rw [hseq_succ n, hseq_succ (n + 1)]
        _ ≤ q * (q ^ n * dist (f (seq 0)) (f (seq 1))) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = q ^ (n + 1) * dist (f (seq 0)) (f (seq 1)) := by rw [pow_succ']; ring
  have hlim0 : Filter.Tendsto (fun n ↦ dist (f (seq n)) (f (seq (n + 1))))
      Filter.atTop (nhds 0) := by
    have hgeom : Filter.Tendsto (fun n : ℕ ↦ q ^ n * dist (f (seq 0)) (f (seq 1)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const
        (dist (f (seq 0)) (f (seq 1)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun _ ↦ dist_nonneg) hstep_bound
  obtain ⟨ε, hε, hsep⟩ := hud
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
  have hstep_eq : ∀ n ≥ N, f (seq n) = f (seq (n + 1)) := by
    intro n hn
    refine hsep _ _ ?_
    have h0 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h0
  let z : X := f (seq (N + 1))
  have hfzN : f (seq N) = z := hstep_eq N le_rfl
  have hfzN2 : f (seq (N + 2)) = z := (hstep_eq (N + 1) (Nat.le_succ N)).symm
  have hgz1 : g (seq (N + 1)) = z := (hseq_succ N).trans hfzN
  have hgz2 : g (seq (N + 2)) = z := (hseq_succ (N + 1)).trans rfl
  have hgz : g z = z := by
    have hle : dist (g z) z ≤ q * dist (g z) z := by
      calc dist (g z) z = dist (g (f (seq (N + 1)))) (f (seq (N + 1))) := rfl
        _ = dist (f (g (seq (N + 1)))) (f (seq (N + 1))) := by rw [hcomm (seq (N + 1))]
        _ ≤ q * dist (g (g (seq (N + 1)))) (g (seq (N + 1))) := hcontr _ _
        _ = q * dist (g z) z := by rw [hgz1]
    have hd0 : dist (g z) z = 0 := by nlinarith [dist_nonneg (x := g z) (y := z)]
    exact eq_of_dist_eq_zero hd0
  have hfz : f z = z := by
    have hle : dist (f z) (f (seq (N + 2))) ≤ q * dist (g z) (g (seq (N + 2))) :=
      hcontr z (seq (N + 2))
    rw [hfzN2, hgz2, hgz, dist_self, mul_zero] at hle
    exact eq_of_dist_eq_zero (le_antisymm hle dist_nonneg)
  refine ⟨z, ⟨hfz, hgz⟩, fun z₁ ⟨hfz₁, hgz₁⟩ ↦ ?_⟩
  have hle : dist z₁ z ≤ q * dist z₁ z := by
    calc dist z₁ z = dist (f z₁) (f z) := by rw [hfz₁, hfz]
      _ ≤ q * dist (g z₁) (g z) := hcontr z₁ z
      _ = q * dist z₁ z := by rw [hgz₁, hgz]
  have hd0 : dist z₁ z = 0 := by nlinarith [dist_nonneg (x := z₁) (y := z)]
  exact eq_of_dist_eq_zero hd0

/-- Proposition 7.3 (shortest-path case): On a connected digital metric space $(X, d, \kappa)$
with the shortest-path metric $d$, if $d(fx, fy) \le q\, d(gx, gy)$ for $0 < q < 1$ and
$g \in C(X, \kappa)$, then $f$ is constant. -/
theorem isConst_of_dominated_shortestPath_cont {X : Type*} {G : SimpleGraph X} (hG : G.Connected)
    {f g : X → X} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hcontr : ∀ x y : X, (G.dist (f x) (f y) : ℝ) ≤ q * (G.dist (g x) (g y) : ℝ))
    (hg : IsDigitallyContinuous G G g) (a b : X) :
    f a = f b := by
  rw [isDigitallyContinuous_iff] at hg
  have hadj_eq : ∀ x y : X, G.Adj x y → f x = f y := by
    intro x y hadj
    have hgle : (G.dist (g x) (g y) : ℝ) ≤ 1 := by
      rcases hg x y hadj with h | h
      · exact le_of_eq (by exact_mod_cast G.dist_eq_one_iff_adj.mpr h)
      · simp [h]
    have hflt : (G.dist (f x) (f y) : ℝ) < 1 := by
      calc (G.dist (f x) (f y) : ℝ) ≤ q * (G.dist (g x) (g y) : ℝ) := hcontr x y
        _ ≤ q * 1 := mul_le_mul_of_nonneg_left hgle hq0.le
        _ = q := mul_one q
        _ < 1 := hq1
    have hf0 : G.dist (f x) (f y) = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hflt)
    exact (hG.dist_eq_zero_iff).mp hf0
  obtain ⟨w⟩ := hG a b
  induction w with
  | nil => rfl
  | @cons u v z huv _ ih => exact (hadj_eq u v huv).trans ih

/-- Proposition 7.3 ($\ell_p$ metric with $c_1$-adjacency case): On a $c_1$-connected subset
$X \subseteq \mathbb{Z}^n$ with an $\ell_p$ metric ($p > 0$), if $d(fx, fy) \le q\, d(gx, gy)$
for $0 < q < 1$ and $g \in C(X, c_1)$, then $f$ is constant. -/
theorem isConst_of_dominated_lp_cont {n : ℕ} {X : Set (Fin n → ℤ)}
    (hconn : IsDigitalConnected ((cuGraph n 1).induce X)) {p : ℝ} (hp : 0 < p)
    {f g : X → X} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hcontr : ∀ x y : X, lpDist p (f x).1 (f y).1 ≤ q * lpDist p (g x).1 (g y).1)
    (hg : IsDigitallyContinuous ((cuGraph n 1).induce X) ((cuGraph n 1).induce X) g)
    (a b : X) : f a = f b := by
  rw [isDigitallyContinuous_iff] at hg
  have hadj_eq : ∀ x y : X, ((cuGraph n 1).induce X).Adj x y → f x = f y := by
    intro x y hadj
    have hgle : lpDist p (g x).1 (g y).1 ≤ 1 := by
      rcases hg x y hadj with h | h
      · exact lpDist_le_one_of_cuGraph_one_adj hp h
      · simp [h, lpDist_self hp]
    have hflt : lpDist p (f x).1 (f y).1 < 1 := by
      calc lpDist p (f x).1 (f y).1 ≤ q * lpDist p (g x).1 (g y).1 := hcontr x y
        _ ≤ q * 1 := mul_le_mul_of_nonneg_left hgle hq0.le
        _ = q := mul_one q
        _ < 1 := hq1
    by_contra hne
    have hne_val : (f x).1 ≠ (f y).1 := fun h ↦ hne (Subtype.ext h)
    exact not_lt_of_ge (one_le_lpDist_of_ne hp hne_val) hflt
  obtain ⟨m, qseq, hqseq0, hqseqm, hqstep⟩ := hconn a b
  have hind : ∀ k : ℕ, (hk : k ≤ m) → f (qseq 0) = f (qseq ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      exact (ih hk').trans (hadj_eq _ _ (hqstep ⟨k, Nat.lt_of_succ_le hk⟩))
  calc f a = f (qseq 0) := congrArg f hqseq0.symm
    _ = f (qseq (Fin.last m)) := hind m le_rfl
    _ = f b := congrArg f hqseqm

end RaniContractions

end Papers.arxiv_2307_04969
