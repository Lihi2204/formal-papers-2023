module
/- Source paper attribution (adapted work):
   Adapted from Agelos Georgakopoulos, Alex Wendland (https://arxiv.org/abs/2304.13317v1);
   copyright (c) 2023 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2304_13317/README.md. -/
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Agelos Georgakopoulos and Alex Wendland, "A study of 2-ended graphs via harmonic functions",
arXiv:2304.13317 (v1), https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023
Agelos Georgakopoulos and Alex Wendland, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_13317/README.md.
-/

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.HarmonicSpace
public import PaperLib.GroupTheory.GeometricGroupTheory.SchreierGraph
public import PaperLib.Probability.Percolation.SubcriticalDecay
public import Mathlib.Analysis.Subadditive
public import Mathlib.NumberTheory.Real.GoldenRatio
/-!
# Self-Avoiding Walks, Connective Constant, and the Golden Mean Lower Bound

Formalization under standard Lean axioms of self-avoiding walk counts, the connective constant,
skew-difference-invariant harmonic functions, and the Grimmett--Li golden mean lower bound from
Sections 1 and 4.1 of Agelos Georgakopoulos and Alex Wendland, *"A study of 2-ended graphs via
harmonic functions"* (`arXiv:2304.13317v1`, <https://arxiv.org/abs/2304.13317v1>).

## Main declarations

* **Self-avoiding walk counts and submultiplicativity**: `SimpleGraph.sawCount`,
  `SimpleGraph.sawCount_def`, `SimpleGraph.sawCount_zero`, `SimpleGraph.sawCount_one`,
  `SimpleGraph.Iso.sawCount_eq`, `SimpleGraph.sawCount_eq_of_isVertexTransitive`,
  `(sawCount_le_pow_of_degree_le (G := SimpleGraph))`,
  `SimpleGraph.submultiplicative_sawCount_of_isVertexTransitive`.
* **Connective constant and Fekete's limit characterization**:
  `SimpleGraph.vertexConnectiveConstant`, `SimpleGraph.vertexConnectiveConstant_def`,
  `SimpleGraph.connectiveConstant`, `SimpleGraph.connectiveConstant_def`,
  `SimpleGraph.Iso.connectiveConstant_eq`, `(connectiveConstant_nonneg (G := SimpleGraph))`,
  `SimpleGraph.isBoundedUnder_sawCount_rpow_of_degree_le`,
  `(isCoboundedUnder_sawCount_rpow (G := SimpleGraph))`,
  `SimpleGraph.bddAbove_range_vertexConnectiveConstant_of_degree_le`,
  `SimpleGraph.tendsto_sawCount_rpow_connectiveConstant_of_isVertexTransitive`,
  `SimpleGraph.le_connectiveConstant_of_even_sawCount`,
  `SimpleGraph.le_connectiveConstant_of_sawCount`.
* **Two-way infinite path benchmark (`SimpleGraph.hasse ℤ`)**:
  `SimpleGraph.sawCount_hasse_int`, `SimpleGraph.connectiveConstant_hasse_int`,
  `SimpleGraph.connectiveConstant_hasse_int_lt_goldenRatio`,
  `SimpleGraph.exists_counterexample_muphi`.
* **Skew-difference-invariant harmonic functions and the golden mean bound**:
  `SimpleGraph.IsSkewDiffInvariant`, `SimpleGraph.isSkewDiffInvariant_def`,
  `SimpleGraph.isSkewDiffInvariant_iff`, `SimpleGraph.IsSkewDiffInvariant.abs_sub_eq`,
  `SimpleGraph.IsSkewDiffInvariant.neg`, `SimpleGraph.IsSkewDiffInvariant.smul`,
  `SimpleGraph.goldenRatio_le_connectiveConstant_of_isSkewDiffInvariant`,
  `SimpleGraph.goldenRatio_le_connectiveConstant_of_exists_degree_ge_three`.

## Source correspondence

Anchored to `2-ended.tex` (`arXiv:2304.13317v1`):
* Connective constant $\mu(G)$ (`2-ended.tex:106`): `sawCount`, `vertexConnectiveConstant`,
  `connectiveConstant`, `submultiplicative_sawCount_of_isVertexTransitive`,
  `tendsto_sawCount_rpow_connectiveConstant_of_isVertexTransitive`.
* `\label{muphi}` (`2-ended.tex:107-110`, `2-ended.tex:346-356`): `exists_counterexample_muphi`,
  `sawCount_hasse_int`, `connectiveConstant_hasse_int`,
  `connectiveConstant_hasse_int_lt_goldenRatio`,
  `goldenRatio_le_connectiveConstant_of_isSkewDiffInvariant`,
  `goldenRatio_le_connectiveConstant_of_exists_degree_ge_three`.
* `\label{skew}` (`2-ended.tex:350-352`): `IsSkewDiffInvariant`, `isSkewDiffInvariant_iff`,
  `IsSkewDiffInvariant.abs_sub_eq`.

## Formalization Notes

* `\label{muphi}` (`2-ended.tex:107-109`, `arXiv:2304.13317v1`) states without degree restriction
  that every $2$-ended vertex-transitive graph $G$ satisfies $\mu(G) \ge \phi$, whereas the
  abstract (`2-ended.tex:50`, *"non-degenerate"*), the immediately following discussion
  (`2-ended.tex:110`, *"other than the 2-way infinite path"*), and Section 4.1
  (`2-ended.tex:346, 349`, *"cubic"* and *"degree at least 4"*) exclude the $2$-way infinite path
  $\mathbb{Z}$. Indeed, `SimpleGraph.hasse ℤ` is connected, locally finite, $2$-ended
  (`endCount = 2`), and vertex-transitive, yet satisfies `sawCount x n = 2` for all $n \ge 1$ and
  `connectiveConstant = 1 < Real.goldenRatio` (`exists_counterexample_muphi`). Requiring degree at
  least $3$ (`∀ v, 3 ≤ G.degree v`, equivalently `∃ v, 3 ≤ G.degree v` by vertex-transitivity)
  excludes the $2$-regular bi-infinite path and yields the sharp golden mean lower bound across all
  degrees $k \ge 3$ (`goldenRatio_le_connectiveConstant_of_isSkewDiffInvariant`).
-/

@[expose] public section

open Set Finset Filter BigOperators
open scoped Topology

namespace Papers.arxiv_2304_13317
open SimpleGraph

/-! ### 1. Self-Avoiding Walk Counts and Submultiplicativity -/

section SawCount

variable {V W : Type*}
/-- Number $c_n(v)$ of self-avoiding walks (rooted simple paths) of length $n$ in $G$ starting at
vertex $v$. -/
noncomputable def sawCount (G : SimpleGraph V) (v : V) (n : ℕ) : ℕ :=
  Nat.card (G.RootedSimplePath v n)

/-- Definitional expansion of `SimpleGraph.sawCount`. -/
theorem sawCount_def (G : SimpleGraph V) (v : V) (n : ℕ) :
    (sawCount G) v n = Nat.card (G.RootedSimplePath v n) := rfl

/-- At length $0$, there is a unique self-avoiding walk from $v$ (the trivial walk). -/
@[simp, grind =]
theorem sawCount_zero (G : SimpleGraph V) (v : V) : (sawCount G) v 0 = 1 :=
  natCard_rootedSimplePath_zero G v

private def nilRootedSimplePath (G : SimpleGraph V) (v : V) : G.RootedSimplePath v 0 :=
  ⟨v, ⟨.nil, .nil, rfl⟩⟩

private def consRootedSimplePath {G : SimpleGraph V} {v y : V} {n : ℕ}
    (h : G.Adj v y) (p : G.RootedSimplePath y n) (hv : v ∉ p.2.1.support) :
    G.RootedSimplePath v (n + 1) :=
  ⟨p.1, ⟨.cons h p.2.1, .cons p.2.2.1 hv, by simp [p.2.2.2]⟩⟩

private lemma consRootedSimplePath_congr {G : SimpleGraph V} {v y : V} {n : ℕ}
    (h₁ h₂ : G.Adj v y) {p₁ p₂ : G.RootedSimplePath y n} (hp : p₁ = p₂)
    (hv₁ : v ∉ p₁.2.1.support) (hv₂ : v ∉ p₂.2.1.support) :
    consRootedSimplePath h₁ p₁ hv₁ = consRootedSimplePath h₂ p₂ hv₂ := by
  subst hp; rfl

private lemma consRootedSimplePath_getVert_one {G : SimpleGraph V} {v y : V} {n : ℕ}
    (h : G.Adj v y) (p : G.RootedSimplePath y n) (hv : v ∉ p.2.1.support) :
    (consRootedSimplePath h p hv).2.1.getVert 1 = y := by simp [consRootedSimplePath]

private lemma consRootedSimplePath_injective {G : SimpleGraph V} {v y : V} {n : ℕ}
    (h : G.Adj v y) :
    Function.Injective (fun p : {q : G.RootedSimplePath y n // v ∉ q.2.1.support} ↦
      consRootedSimplePath h p.1 p.2) := by
  rintro ⟨⟨u₁, w₁, _, _⟩, _⟩ ⟨⟨u₂, w₂, _, _⟩, _⟩ heq
  rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hw⟩
  have hcons : (.cons h w₁ : G.Walk v u₁) = .cons h w₂ := congrArg Subtype.val (eq_of_heq hw)
  have hw_eq : w₁ = w₂ := eq_of_heq (Walk.cons.inj hcons).2
  subst hw_eq; rfl

private noncomputable def pushStep {G : SimpleGraph V} {v y : V} {n : ℕ}
    (h : G.Adj v y) (S : Finset (G.RootedSimplePath y n))
    (hv : ∀ p ∈ S, v ∉ p.2.1.support) : Finset (G.RootedSimplePath v (n + 1)) :=
  S.attach.map ⟨fun p ↦ consRootedSimplePath h p.1 (hv p.1 p.2), fun p₁ p₂ heq ↦ by
    have hinj := @consRootedSimplePath_injective _ _ _ _ _ h
      ⟨p₁.1, hv p₁.1 p₁.2⟩ ⟨p₂.1, hv p₂.1 p₂.2⟩ heq
    exact Subtype.ext (Subtype.mk.inj hinj)⟩

private lemma card_pushStep {G : SimpleGraph V} {v y : V} {n : ℕ}
    (h : G.Adj v y) (S : Finset (G.RootedSimplePath y n)) (hv : ∀ p ∈ S, v ∉ p.2.1.support) :
    (pushStep h S hv).card = S.card := by simp [pushStep]

private lemma mem_pushStep_iff {G : SimpleGraph V} {v y : V} {n : ℕ}
    {h : G.Adj v y} {S : Finset (G.RootedSimplePath y n)}
    {hv : ∀ p ∈ S, v ∉ p.2.1.support} {q : G.RootedSimplePath v (n + 1)} :
    q ∈ pushStep h S hv ↔
      ∃ (p : G.RootedSimplePath y n) (hp : p ∈ S), q = consRootedSimplePath h p (hv p hp) := by
  simp only [pushStep, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨p, hp, hq⟩ ↦ ⟨p, hp, hq.symm⟩, fun ⟨p, hp, hq⟩ ↦ ⟨p, hp, hq.symm⟩⟩

private lemma getVert_one_of_mem_pushStep {G : SimpleGraph V} {v y : V} {n : ℕ}
    {h : G.Adj v y} {S : Finset (G.RootedSimplePath y n)}
    {hv : ∀ p ∈ S, v ∉ p.2.1.support} {q : G.RootedSimplePath v (n + 1)}
    (hq : q ∈ pushStep h S hv) : q.2.1.getVert 1 = y := by
  obtain ⟨p, hp, rfl⟩ := mem_pushStep_iff.mp hq
  exact consRootedSimplePath_getVert_one h p (hv p hp)

private lemma support_of_mem_pushStep {G : SimpleGraph V} {v y : V} {n : ℕ}
    {h : G.Adj v y} {S : Finset (G.RootedSimplePath y n)}
    {hv : ∀ p ∈ S, v ∉ p.2.1.support} {q : G.RootedSimplePath v (n + 1)}
    (hq : q ∈ pushStep h S hv) {z : V} (hz : z ∈ q.2.1.support) :
    z = v ∨ ∃ p ∈ S, z ∈ p.2.1.support := by
  obtain ⟨p, hp, rfl⟩ := mem_pushStep_iff.mp hq
  rcases List.mem_cons.mp (Walk.support_cons h p.2.1 ▸ hz) with rfl | hz'
  · exact Or.inl rfl
  · exact Or.inr ⟨p, hp, hz'⟩

private lemma disjoint_pushStep_of_ne {G : SimpleGraph V} {v y₁ y₂ : V} {n : ℕ}
    (h₁ : G.Adj v y₁) (h₂ : G.Adj v y₂) (hne : y₁ ≠ y₂)
    {S₁ : Finset (G.RootedSimplePath y₁ n)} {S₂ : Finset (G.RootedSimplePath y₂ n)}
    {hv₁ : ∀ p ∈ S₁, v ∉ p.2.1.support} {hv₂ : ∀ p ∈ S₂, v ∉ p.2.1.support} :
    Disjoint (pushStep h₁ S₁ hv₁) (pushStep h₂ S₂ hv₂) :=
  Finset.disjoint_left.mpr fun _ hq₁ hq₂ ↦
    hne ((getVert_one_of_mem_pushStep hq₁).symm.trans (getVert_one_of_mem_pushStep hq₂))

private noncomputable def pushStep2 {G : SimpleGraph V} {v y w : V} {n : ℕ}
    (h₁ : G.Adj v y) (h₂ : G.Adj y w) (S : Finset (G.RootedSimplePath w n))
    (hy : ∀ p ∈ S, y ∉ p.2.1.support) (hv : ∀ p ∈ S, v ∉ p.2.1.support) :
    Finset (G.RootedSimplePath v (n + 2)) :=
  pushStep h₁ (pushStep h₂ S hy) fun _ hq hmem ↦ by
    rcases support_of_mem_pushStep hq hmem with hvy | ⟨p, hp, hvp⟩
    · exact h₁.ne hvy
    · exact hv p hp hvp

private lemma card_pushStep2 {G : SimpleGraph V} {v y w : V} {n : ℕ}
    (h₁ : G.Adj v y) (h₂ : G.Adj y w) (S : Finset (G.RootedSimplePath w n))
    (hy : ∀ p ∈ S, y ∉ p.2.1.support) (hv : ∀ p ∈ S, v ∉ p.2.1.support) :
    (pushStep2 h₁ h₂ S hy hv).card = S.card := by simp [pushStep2, card_pushStep]

private lemma getVert_one_of_mem_pushStep2 {G : SimpleGraph V} {v y w : V} {n : ℕ}
    {h₁ : G.Adj v y} {h₂ : G.Adj y w} {S : Finset (G.RootedSimplePath w n)}
    {hy : ∀ p ∈ S, y ∉ p.2.1.support} {hv : ∀ p ∈ S, v ∉ p.2.1.support}
    {q : G.RootedSimplePath v (n + 2)} (hq : q ∈ pushStep2 h₁ h₂ S hy hv) :
    q.2.1.getVert 1 = y := getVert_one_of_mem_pushStep hq

private lemma getVert_two_of_mem_pushStep2 {G : SimpleGraph V} {v y w : V} {n : ℕ}
    {h₁ : G.Adj v y} {h₂ : G.Adj y w} {S : Finset (G.RootedSimplePath w n)}
    {hy : ∀ p ∈ S, y ∉ p.2.1.support} {hv : ∀ p ∈ S, v ∉ p.2.1.support}
    {q : G.RootedSimplePath v (n + 2)} (hq : q ∈ pushStep2 h₁ h₂ S hy hv) :
    q.2.1.getVert 2 = w := by
  obtain ⟨p₁, hp₁, rfl⟩ := mem_pushStep_iff.mp hq
  obtain ⟨_, _, rfl⟩ := mem_pushStep_iff.mp hp₁
  simp [consRootedSimplePath]

private lemma support_of_mem_pushStep2 {G : SimpleGraph V} {v y w : V} {n : ℕ}
    {h₁ : G.Adj v y} {h₂ : G.Adj y w} {S : Finset (G.RootedSimplePath w n)}
    {hy : ∀ p ∈ S, y ∉ p.2.1.support} {hv : ∀ p ∈ S, v ∉ p.2.1.support}
    {q : G.RootedSimplePath v (n + 2)} (hq : q ∈ pushStep2 h₁ h₂ S hy hv)
    {z : V} (hz : z ∈ q.2.1.support) :
    z = v ∨ z = y ∨ ∃ p ∈ S, z ∈ p.2.1.support := by
  rcases support_of_mem_pushStep hq hz with rfl | ⟨p₁, hp₁, hzp₁⟩
  · exact Or.inl rfl
  · rcases support_of_mem_pushStep hp₁ hzp₁ with rfl | ⟨p, hp, hzp⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨p, hp, hzp⟩)

/-- On a locally finite graph $G$, the number of self-avoiding walks of length $1$ from $v$ equals
`G.degree v`. -/
theorem sawCount_one (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    (sawCount G) v 1 = G.degree v := by
  have hbij : Function.Bijective (fun y : G.neighborSet v ↦
      consRootedSimplePath y.2 (nilRootedSimplePath G y.1)
        (by simp [nilRootedSimplePath, y.2.ne])) := by
    refine ⟨fun y₁ y₂ heq ↦ Subtype.ext (Sigma.mk.inj_iff.mp heq).1, fun p ↦ ?_⟩
    rcases p with ⟨u, w, hp, hlen⟩
    cases w with
    | nil => simp at hlen
    | @cons _ y _ h q =>
      cases q with
      | nil => exact ⟨⟨u, h⟩, rfl⟩
      | cons _ _ => simp at hlen
  rw [sawCount_def, ← Nat.card_congr (Equiv.ofBijective _ hbij),
    Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

private lemma map_isPath {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    ∀ {v u : V} {w : G.Walk v u}, w.IsPath → (w.map e.toHom).IsPath
  | _, _, .nil, _ => .nil
  | v, _, @Walk.cons _ _ _ _ _ _ q, hp =>
    .cons (map_isPath e hp.of_cons) fun hmem ↦ by
      rw [Walk.support_map, List.mem_map] at hmem
      obtain ⟨z, hz, hez⟩ := hmem
      exact (List.nodup_cons.mp hp.support_nodup).1 (e.injective hez ▸ hz)

private def mapRootedSimplePathFun {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (n : ℕ) (p : G.RootedSimplePath v n) : H.RootedSimplePath (e v) n :=
  ⟨e p.1, ⟨p.2.1.map e.toHom, map_isPath e p.2.2.1, by rw [Walk.length_map, p.2.2.2]⟩⟩

private lemma mapWalk_injective {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    ∀ {v u : V} (w₁ w₂ : G.Walk v u), w₁.map e.toHom = w₂.map e.toHom → w₁ = w₂
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ _, h => nomatch h
  | _, _, .cons _ _, .nil, h => nomatch h
  | _, _, @Walk.cons _ _ _ y₁ _ _ q₁, @Walk.cons _ _ _ y₂ _ _ q₂, heq => by
    have hcons := Walk.cons.inj heq
    have hy : y₁ = y₂ := e.injective hcons.1
    subst hy
    have hq : q₁ = q₂ := mapWalk_injective e q₁ q₂ (eq_of_heq hcons.2)
    subst hq; rfl

private lemma mapRootedSimplePathFun_bijective {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (n : ℕ) :
    Function.Bijective (mapRootedSimplePathFun e v n) := by
  refine ⟨?_, fun q ↦ ?_⟩
  · rintro ⟨u₁, w₁, _, _⟩ ⟨u₂, w₂, _, _⟩ heq
    rcases Sigma.mk.inj_iff.mp heq with ⟨hu, hw⟩
    have hu' : u₁ = u₂ := e.injective hu; subst hu'
    have hw' : w₁ = w₂ := mapWalk_injective e w₁ w₂ (congrArg Subtype.val (eq_of_heq hw))
    subst hw'; rfl
  · induction n generalizing v with
    | zero => exact ⟨nilRootedSimplePath G v, Subsingleton.elim _ _⟩
    | succ m ih =>
      rcases q with ⟨w_end, wq, hp, hlen⟩
      cases wq with
      | nil => simp at hlen
      | @cons _ y' _ h q' =>
        obtain ⟨y, rfl⟩ : ∃ y : V, e y = y' := ⟨e.symm y', e.apply_symm_apply y'⟩
        have hadj : G.Adj v y := e.map_rel_iff.mp h
        obtain ⟨p', hp'⟩ := ih y ⟨w_end, ⟨q', hp.of_cons, Nat.succ.inj hlen⟩⟩
        have hv_not : v ∉ p'.2.1.support := fun hv ↦ by
          have hmem : e v ∈ (p'.2.1.map e.toHom).support :=
            Walk.support_map e.toHom p'.2.1 ▸ List.mem_map_of_mem hv
          have hsupp : (p'.2.1.map e.toHom).support = q'.support := by
            change (mapRootedSimplePathFun e y m p').2.1.support = q'.support
            rw [hp']
          exact (List.nodup_cons.mp hp.support_nodup).1 (hsupp ▸ hmem)
        refine ⟨consRootedSimplePath hadj p' hv_not, ?_⟩
        rcases p' with ⟨u', w', _, _⟩
        rcases Sigma.mk.inj_iff.mp hp' with ⟨rfl, hqw⟩
        have hqw' : w'.map e.toHom = q' := congrArg Subtype.val (eq_of_heq hqw)
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext
          (by simp [mapRootedSimplePathFun, consRootedSimplePath, hqw'])))

/-- Graph isomorphisms preserve self-avoiding walk counts. -/
theorem Iso.sawCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) (n : ℕ) :
    (sawCount H) (e v) n = (sawCount G) v n := by
  rw [sawCount_def, sawCount_def,
    Nat.card_congr (Equiv.ofBijective _ (mapRootedSimplePathFun_bijective e v n)).symm]

/-- On a vertex-transitive graph, `G.sawCount v n` is independent of the starting vertex $v$. -/
theorem sawCount_eq_of_isVertexTransitive {G : SimpleGraph V} (hvt : G.IsVertexTransitive)
    (u v : V) (n : ℕ) : (sawCount G) u n = (sawCount G) v n := by
  obtain ⟨e, rfl⟩ := hvt u v; exact ((Iso.sawCount_eq e) u n).symm

/-- On a locally finite graph whose vertex degrees are bounded above by $D$, the self-avoiding walk
count satisfies `G.sawCount v n ≤ D ^ n` for all $n \in \mathbb{N}$. -/
theorem sawCount_le_pow_of_degree_le {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ u : V, G.degree u ≤ D) (v : V) (n : ℕ) : (sawCount G) v n ≤ D ^ n := by
  cases n with
  | zero => simp
  | succ k =>
    calc (sawCount G) v (k + 1)
        ≤ D * (D - 1) ^ k :=
          G.natCard_rootedSimplePath_le_of_locallyFinite hdeg v (Nat.succ_pos k)
      _ ≤ D * D ^ k := Nat.mul_le_mul_left D (Nat.pow_le_pow_left (Nat.sub_le D 1) k)
      _ = D ^ (k + 1) := (pow_succ' D k).symm

private lemma zero_add_len {n k : ℕ} (h : k = 0 + n) : k = n := by omega
private lemma succ_add_len {m n k : ℕ} (h : k + 1 = m + 1 + n) : k = m + n := by omega
private lemma nil_ne_succ_add {m n : ℕ} (h : 0 = m + 1 + n) : False := by omega

private def splitRootedAt {G : SimpleGraph V} :
    ∀ (m : ℕ) {n : ℕ} {v : V} (p : G.RootedSimplePath v (m + n)),
      {s : (p₁ : G.RootedSimplePath v m) × G.RootedSimplePath p₁.1 n //
        ∀ z ∈ s.1.2.1.support, z ∈ p.2.1.support}
  | 0, _, v, p =>
    ⟨⟨nilRootedSimplePath G v, ⟨p.1, ⟨p.2.1, p.2.2.1, zero_add_len p.2.2.2⟩⟩⟩,
      fun z hz ↦ (by simpa [nilRootedSimplePath] using hz : z = v) ▸ p.2.1.start_mem_support⟩
  | _ + 1, _, _, ⟨_, ⟨.nil, _, hlen⟩⟩ => False.elim (nil_ne_succ_add hlen)
  | m + 1, _, v, ⟨u, ⟨@Walk.cons _ _ _ _ _ h q, hw, hlen⟩⟩ =>
    let s' := splitRootedAt m ⟨u, ⟨q, hw.of_cons, succ_add_len hlen⟩⟩
    have hv_not : v ∉ s'.1.1.2.1.support :=
      fun hv ↦ (List.nodup_cons.mp hw.support_nodup).1 (s'.2 v hv)
    ⟨⟨consRootedSimplePath h s'.1.1 hv_not, s'.1.2⟩, fun z hz ↦ by
      rcases List.mem_cons.mp (Walk.support_cons h s'.1.1.2.1 ▸ hz) with rfl | hz'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem v (s'.2 z hz')⟩

private lemma splitRootedAt_injective {G : SimpleGraph V} :
    ∀ (m : ℕ) {n : ℕ} {v : V} (p₁ p₂ : G.RootedSimplePath v (m + n)),
      (splitRootedAt m p₁).1 = (splitRootedAt m p₂).1 → p₁ = p₂ := by
  intro m; induction m with
  | zero =>
    rintro _ _ ⟨u₁, w₁, _, _⟩ ⟨u₂, w₂, _, _⟩ heq
    rcases Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) with ⟨rfl, hw⟩
    have hw' : w₁ = w₂ := congrArg Subtype.val (eq_of_heq hw)
    subst hw'; rfl
  | succ m ih =>
    rintro n v ⟨u₁, w₁, hw₁, hl₁⟩ ⟨u₂, w₂, hw₂, hl₂⟩ heq
    cases w₁ with
    | nil => exact False.elim (nil_ne_succ_add hl₁)
    | @cons _ y₁ _ h₁ q₁ =>
      cases w₂ with
      | nil => exact False.elim (nil_ne_succ_add hl₂)
      | @cons _ y₂ _ h₂ q₂ =>
        dsimp only [splitRootedAt] at heq
        rcases Sigma.mk.inj_iff.mp heq with ⟨hhead, htail⟩
        have hy : y₁ = y₂ := by
          have hg := congrArg (fun r : G.RootedSimplePath v (m + 1) ↦ r.2.1.getVert 1) hhead
          simpa [consRootedSimplePath] using hg
        subst hy
        let r₁ := splitRootedAt m ⟨u₁, ⟨q₁, hw₁.of_cons, succ_add_len hl₁⟩⟩
        let r₂ := splitRootedAt m ⟨u₂, ⟨q₂, hw₂.of_cons, succ_add_len hl₂⟩⟩
        have hnot₁ : v ∉ r₁.1.1.2.1.support :=
          fun hv ↦ (List.nodup_cons.mp hw₁.support_nodup).1 (r₁.2 v hv)
        have hnot₂ : v ∉ r₂.1.1.2.1.support :=
          fun hv ↦ (List.nodup_cons.mp hw₂.support_nodup).1 (r₂.2 v hv)
        have hs₁ : r₁.1.1 = r₂.1.1 := Subtype.mk.inj
          (@consRootedSimplePath_injective _ _ _ _ _ h₁ ⟨r₁.1.1, hnot₁⟩ ⟨r₂.1.1, hnot₂⟩ hhead)
        have hq_eq := ih ⟨u₁, ⟨q₁, hw₁.of_cons, succ_add_len hl₁⟩⟩
          ⟨u₂, ⟨q₂, hw₂.of_cons, succ_add_len hl₂⟩⟩ (Sigma.ext hs₁ htail)
        rcases Sigma.mk.inj_iff.mp hq_eq with ⟨rfl, hqw⟩
        have hqw' : q₁ = q₂ := congrArg Subtype.val (eq_of_heq hqw)
        subst hqw'; rfl

/-- On a locally finite vertex-transitive graph $G$, the self-avoiding walk count sequence
$n \mapsto c_n(v)$ is submultiplicative: $c_{m + n}(v) \le c_m(v) \, c_n(v)$. -/
theorem submultiplicative_sawCount_of_isVertexTransitive {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (v : V) :
    Submultiplicative (fun n : ℕ ↦ ((sawCount G) v n : ℝ)) := by
  intro m n; dsimp only
  exact_mod_cast (show (sawCount G) v (m + n) ≤ (sawCount G) v m * (sawCount G) v n by
    let _ : Fintype (G.RootedSimplePath v m) := Fintype.ofFinite _
    calc (sawCount G) v (m + n)
        ≤ Nat.card ((p₁ : G.RootedSimplePath v m) × G.RootedSimplePath p₁.1 n) :=
          Nat.card_le_card_of_injective (fun p ↦ (splitRootedAt m p).1)
            (fun p₁ p₂ h ↦ splitRootedAt_injective m p₁ p₂ h)
      _ = ∑ p₁ : G.RootedSimplePath v m, (sawCount G) p₁.1 n := Nat.card_sigma
      _ = ∑ _p₁ : G.RootedSimplePath v m, (sawCount G) v n :=
          Finset.sum_congr rfl fun p₁ _ ↦ sawCount_eq_of_isVertexTransitive hvt p₁.1 v n
      _ = (sawCount G) v m * (sawCount G) v n := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
            ← sawCount_def])

end SawCount

/-! ### 2. Connective Constant and Fekete's Limit Characterization -/

section ConnectiveConstant

variable {V W : Type*}

/-- Vertexwise connective constant $\mu(G, v) = \limsup_{n \to \infty} c_n(v)^{1/n}$ of a simple
graph $G$ at vertex $v$. -/
noncomputable def vertexConnectiveConstant (G : SimpleGraph V) (v : V) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ ((sawCount G) v n : ℝ) ^ (n : ℝ)⁻¹) Filter.atTop

/-- Definitional expansion of `SimpleGraph.vertexConnectiveConstant`. -/
theorem vertexConnectiveConstant_def (G : SimpleGraph V) (v : V) :
    (vertexConnectiveConstant G) v =
      Filter.limsup (fun n : ℕ ↦ ((sawCount G) v n : ℝ) ^ (n : ℝ)⁻¹) Filter.atTop := rfl

/-- Connective constant $\mu(G) = \sup_{v \in V} \mu(G, v)$ of a simple graph $G$. -/
noncomputable def connectiveConstant (G : SimpleGraph V) : ℝ :=
  sSup (Set.range (vertexConnectiveConstant G))

/-- Definitional expansion of `SimpleGraph.connectiveConstant`. -/
theorem connectiveConstant_def (G : SimpleGraph V) :
    (connectiveConstant G) = sSup (Set.range (vertexConnectiveConstant G)) := rfl

private lemma sawCount_rpow_le_of_degree_le {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ u : V, G.degree u ≤ D) (v : V) {n : ℕ} (hn : 1 ≤ n) :
    ((sawCount G) v n : ℝ) ^ (n : ℝ)⁻¹ ≤ (D : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle : ((sawCount G) v n : ℝ) ≤ (D : ℝ) ^ n := by
    exact_mod_cast (sawCount_le_pow_of_degree_le (G := G)) hdeg v n
  calc ((sawCount G) v n : ℝ) ^ (n : ℝ)⁻¹
      ≤ ((D : ℝ) ^ n) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (inv_nonneg.mpr hn_pos.le)
    _ = (D : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D),
          mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

/-- On a locally finite graph of maximum degree at most $D$, the sequence
$n \mapsto c_n(v)^{1/n}$ is eventually bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_sawCount_rpow_of_degree_le {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ u : V, G.degree u ≤ D) (v : V) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ ((sawCount G) v n : ℝ) ^ (n : ℝ)⁻¹) :=
  ⟨(D : ℝ), Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ sawCount_rpow_le_of_degree_le hdeg v hn⟩⟩

/-- The sequence $n \mapsto c_n(v)^{1/n}$ is cobounded under `(· ≤ ·)` along `Filter.atTop`. -/
theorem isCoboundedUnder_sawCount_rpow (G : SimpleGraph V) (v : V) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ ((sawCount G) v n : ℝ) ^ (n : ℝ)⁻¹) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- On a locally finite graph of maximum degree at most $D$, the range of
`G.vertexConnectiveConstant` is bounded above. -/
theorem bddAbove_range_vertexConnectiveConstant_of_degree_le {G : SimpleGraph V} [G.LocallyFinite]
    {D : ℕ} (hdeg : ∀ u : V, G.degree u ≤ D) :
    BddAbove (Set.range (vertexConnectiveConstant G)) := by
  refine ⟨(D : ℝ), ?_⟩
  rintro _ ⟨v, rfl⟩
  exact Filter.limsup_le_of_le ((isCoboundedUnder_sawCount_rpow (G := G)) v)
    (Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ sawCount_rpow_le_of_degree_le hdeg v hn⟩)

/-- Graph isomorphisms preserve `SimpleGraph.connectiveConstant`. -/
theorem Iso.connectiveConstant_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (connectiveConstant G) = (connectiveConstant H) := by
  have hv : ∀ v : V, vertexConnectiveConstant H (e v) = vertexConnectiveConstant G v := fun v ↦ by
    simp_rw [vertexConnectiveConstant_def, (Iso.sawCount_eq e)]
  rw [connectiveConstant_def, connectiveConstant_def]
  congr 1; ext x
  exact ⟨fun ⟨v, hx⟩ ↦ ⟨e v, (hv v).trans hx⟩,
    fun ⟨w, hx⟩ ↦ ⟨e.symm w, by rw [← hx, ← hv (e.symm w), e.apply_symm_apply]⟩⟩

/-- For every simple graph `G`, `0 ≤ G.connectiveConstant`. -/
theorem connectiveConstant_nonneg (G : SimpleGraph V) :
    0 ≤ (connectiveConstant G) := by
  rw [connectiveConstant_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨v, rfl⟩
  rw [vertexConnectiveConstant_def, Filter.limsup_eq]
  refine Real.sInf_nonneg fun a ha ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ha
  exact (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans (hN N le_rfl)

/-- **Fekete's limit characterization of the connective constant**: on a locally finite
vertex-transitive graph $G$, for every vertex $v \in V$, `G.vertexConnectiveConstant v` equals
`G.connectiveConstant`, the root sequence $c_n(v)^{1/n}$ converges to `G.connectiveConstant`, and
`G.connectiveConstant = \inf_{n \ge 1} c_n(v)^{1/n}`. -/
theorem tendsto_sawCount_rpow_connectiveConstant_of_isVertexTransitive {G : SimpleGraph V}
    [G.LocallyFinite] (hvt : G.IsVertexTransitive) (v : V) :
    (vertexConnectiveConstant G) v = (connectiveConstant G) ∧
      Filter.Tendsto (fun n : ℕ ↦ ((sawCount G) v n : ℝ) ^ (n : ℝ)⁻¹)
        Filter.atTop (𝓝 (connectiveConstant G)) ∧
      (connectiveConstant G) =
        sInf ((fun n : ℕ ↦ ((sawCount G) v n : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1) := by
  have hsub := submultiplicative_sawCount_of_isVertexTransitive hvt v
  have htend := hsub.tendsto_lim (fun n ↦ Nat.cast_nonneg ((sawCount G) v n))
  have hv_lim : (vertexConnectiveConstant G) v = hsub.lim := htend.limsup_eq
  have hrange : Set.range (vertexConnectiveConstant G) = {(vertexConnectiveConstant G) v} := by
    ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ ⟨v, hx.symm⟩⟩
    rintro ⟨u, rfl⟩
    simp_rw [vertexConnectiveConstant_def, sawCount_eq_of_isVertexTransitive hvt u v]
  have hconn_eq : (connectiveConstant G) = (vertexConnectiveConstant G) v := by
    rw [connectiveConstant_def, hrange, csSup_singleton]
  exact ⟨hconn_eq.symm, hconn_eq ▸ hv_lim ▸ htend, by rw [hconn_eq, hv_lim]; rfl⟩

/-- **Even-length lower-bound criterion for the connective constant**: on a locally finite
vertex-transitive graph $G$, if $c > 0$, $r \ge 0$, and $c \, r^{2m} \le c_{2m}(v)$ for every
$m \ge 1$, then $r \le \mu(G)$. -/
theorem le_connectiveConstant_of_even_sawCount {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (v : V) {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hbound : ∀ m : ℕ, 1 ≤ m → c * r ^ (2 * m) ≤ ((sawCount G) v (2 * m) : ℝ)) :
    r ≤ (connectiveConstant G) := by
  have : Nonempty V := ⟨v⟩
  rcases hr.eq_or_lt with rfl | _
  · exact (connectiveConstant_nonneg (G := G))
  have htend := (tendsto_sawCount_rpow_connectiveConstant_of_isVertexTransitive hvt v).2.1
  have hsubseq : Filter.Tendsto (fun m : ℕ ↦ ((sawCount G) v (2 * m) : ℝ) ^ ((2 * m : ℕ) : ℝ)⁻¹)
      Filter.atTop (𝓝 (connectiveConstant G)) :=
    htend.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hexp_zero : Filter.Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)))
  have hc_one : Filter.Tendsto (fun m : ℕ ↦ c ^ ((2 * m : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝 1) := by
    rw [← Real.rpow_zero c]; exact (Real.continuousAt_const_rpow hc.ne').tendsto.comp hexp_zero
  have hlow_tend : Filter.Tendsto (fun m : ℕ ↦ c ^ ((2 * m : ℕ) : ℝ)⁻¹ * r)
      Filter.atTop (𝓝 r) := by have hmul := hc_one.mul_const r; rwa [one_mul] at hmul
  refine le_of_tendsto_of_tendsto hlow_tend hsubseq (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  calc c ^ ((2 * m : ℕ) : ℝ)⁻¹ * r
      = c ^ ((2 * m : ℕ) : ℝ)⁻¹ * (r ^ (2 * m)) ^ ((2 * m : ℕ) : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast r (2 * m), ← Real.rpow_mul hr,
          mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
    _ = (c * r ^ (2 * m)) ^ ((2 * m : ℕ) : ℝ)⁻¹ :=
        (Real.mul_rpow hc.le (pow_nonneg hr _)).symm
    _ ≤ ((sawCount G) v (2 * m) : ℝ) ^ ((2 * m : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow (mul_nonneg hc.le (pow_nonneg hr _)) (hbound m hm)
          (inv_nonneg.mpr hm_pos.le)

/-- **Lower-bound criterion for the connective constant**: on a locally finite vertex-transitive
graph $G$, if $c > 0$, $r \ge 0$, and $c \, r^n \le c_n(v)$ for every $n \ge 1$, then
$r \le \mu(G)$. -/
theorem le_connectiveConstant_of_sawCount {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (v : V) {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hbound : ∀ n : ℕ, 1 ≤ n → c * r ^ n ≤ ((sawCount G) v n : ℝ)) :
    r ≤ (connectiveConstant G) :=
  le_connectiveConstant_of_even_sawCount hvt v hc hr fun m hm ↦ hbound (2 * m) (by omega)

end ConnectiveConstant

/-! ### 3. Benchmarks and Counterexample on the Bi-Infinite Path `SimpleGraph.hasse ℤ` -/

section HasseIntBenchmark

private lemma hasse_adj_step {s : ℤ} (hs : s = 1 ∨ s = -1) (x : ℤ) :
    (hasse ℤ).Adj x (x + s) := by
  rw [adj_hasse_int_iff]; rcases hs with rfl | rfl <;> omega

private def hasseMonoWalk {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ℕ → ∀ x : ℤ, (u : ℤ) × (hasse ℤ).Walk x u
  | 0, x => ⟨x, .nil⟩
  | k + 1, x => let p := hasseMonoWalk hs k (x + s); ⟨p.1, .cons (hasse_adj_step hs x) p.2⟩

private lemma hasseMonoWalk_length {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∀ (k : ℕ) (x : ℤ), (hasseMonoWalk hs k x).2.length = k
  | 0, _ => rfl
  | k + 1, x => by simp [hasseMonoWalk, hasseMonoWalk_length hs k (x + s)]

private lemma hasseMonoWalk_support {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∀ (k : ℕ) (x : ℤ) {z : ℤ}, z ∈ (hasseMonoWalk hs k x).2.support →
      ∃ j ≤ k, z = x + (j : ℤ) * s
  | 0, x, z, hz => ⟨0, le_rfl, by
      have hzx : z = x := by simpa [hasseMonoWalk] using hz
      simp [hzx]⟩
  | k + 1, x, z, hz => by
    rcases List.mem_cons.mp (by simpa [hasseMonoWalk] using hz) with rfl | hz'
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := hasseMonoWalk_support hs k (x + s) hz'
      exact ⟨j + 1, Nat.succ_le_succ hj, by push_cast; ring⟩

private lemma hasseMonoWalk_notMem {s : ℤ} (hs : s = 1 ∨ s = -1) (k : ℕ) (x : ℤ) :
    x ∉ (hasseMonoWalk hs k (x + s)).2.support := fun hx ↦ by
  obtain ⟨j, _, hj⟩ := hasseMonoWalk_support hs k (x + s) hx
  rcases hs with rfl | rfl <;> omega

private lemma hasseMonoWalk_isPath {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∀ (k : ℕ) (x : ℤ), (hasseMonoWalk hs k x).2.IsPath
  | 0, _ => .nil
  | k + 1, x => .cons (hasseMonoWalk_isPath hs k (x + s)) (hasseMonoWalk_notMem hs k x)

private def hasseMonoRooted {s : ℤ} (hs : s = 1 ∨ s = -1) (k : ℕ) (x : ℤ) :
    (hasse ℤ).RootedSimplePath x k :=
  ⟨(hasseMonoWalk hs k x).1,
    ⟨(hasseMonoWalk hs k x).2, hasseMonoWalk_isPath hs k x, hasseMonoWalk_length hs k x⟩⟩

private lemma hasseMonoRooted_succ {s : ℤ} (hs : s = 1 ∨ s = -1) (k : ℕ) (x : ℤ) :
    hasseMonoRooted hs (k + 1) x =
      consRootedSimplePath (hasse_adj_step hs x) (hasseMonoRooted hs k (x + s))
        (hasseMonoWalk_notMem hs k x) := rfl

private lemma eq_hasseMonoRooted_aux {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∀ (k : ℕ) (x v₀ : ℤ) (hv₀ : v₀ = x + s) (p : (hasse ℤ).RootedSimplePath v₀ k),
      x ∉ p.2.1.support → p = hv₀ ▸ hasseMonoRooted hs k (x + s) := by
  intro k; induction k with
  | zero =>
    intro x v₀ hv₀ p _
    subst hv₀; exact Subsingleton.elim _ _
  | succ k ih =>
    intro x v₀ hv₀ ⟨u, w, hp, hlen⟩ hx_not
    cases w with
    | nil => simp at hlen
    | @cons _ y _ h q =>
      have hy_ne_x : y ≠ x := fun hy ↦ hx_not (hy ▸ List.mem_cons_of_mem _ q.start_mem_support)
      have hy_eq : y = v₀ + s := by
        have hadj := adj_hasse_int_iff.mp h; rcases hs with rfl | rfl <;> omega
      subst hy_eq; subst hv₀
      have hxs_not : x + s ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      have htail := ih (x + s) ((x + s) + s) rfl ⟨u, ⟨q, hp.of_cons, Nat.succ.inj hlen⟩⟩ hxs_not
      rw [hasseMonoRooted_succ]
      exact consRootedSimplePath_congr h _ htail hxs_not _

private lemma hasseMonoRooted_getVert_one {s : ℤ} (hs : s = 1 ∨ s = -1) (k : ℕ) (x : ℤ) :
    (hasseMonoRooted hs (k + 1) x).2.1.getVert 1 = x + s := by
  simp [hasseMonoRooted, hasseMonoWalk]

/-- On the $2$-way infinite path `SimpleGraph.hasse ℤ`, for every starting vertex $x \in \mathbb{Z}$
and every length $n \ge 1$, there are exactly $2$ self-avoiding walks of length $n$. -/
theorem sawCount_hasse_int (x : ℤ) {n : ℕ} (hn : 1 ≤ n) : (sawCount (hasse ℤ)) x n = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let toPath : Bool → (hasse ℤ).RootedSimplePath x (k + 1)
    | true => hasseMonoRooted (.inl rfl) (k + 1) x
    | false => hasseMonoRooted (.inr rfl) (k + 1) x
  let e : Bool ≃ (hasse ℤ).RootedSimplePath x (k + 1) :=
    { toFun := toPath
      invFun := fun p ↦ decide (p.2.1.getVert 1 = x + 1)
      left_inv := fun b ↦ by
        cases b
        · change decide ((hasseMonoRooted (.inr rfl) (k + 1) x).2.1.getVert 1 = x + 1) = false
          rw [hasseMonoRooted_getVert_one]; exact decide_eq_false (by omega)
        · change decide ((hasseMonoRooted (.inl rfl) (k + 1) x).2.1.getVert 1 = x + 1) = true
          rw [hasseMonoRooted_getVert_one]; exact decide_eq_true rfl
      right_inv := fun ⟨u, w, hp, hlen⟩ ↦ by
        cases w with
        | nil => simp at hlen
        | @cons _ y _ h q =>
          have hx_not : x ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
          rcases adj_hasse_int_iff.mp h with hy | hy
          · have hy' : y = x + 1 := by omega
            subst hy'
            have hget : decide ((Walk.cons h q).getVert 1 = x + 1) = true :=
              decide_eq_true (by simp)
            change toPath (decide ((Walk.cons h q).getVert 1 = x + 1)) = _
            rw [hget]; dsimp only [toPath]; rw [hasseMonoRooted_succ]
            exact consRootedSimplePath_congr _ h
              (eq_hasseMonoRooted_aux (.inl rfl) k x (x + 1) rfl
                ⟨u, ⟨q, hp.of_cons, Nat.succ.inj hlen⟩⟩ hx_not).symm _ hx_not
          · have hy' : y = x + (-1) := by omega
            subst hy'
            have hget : decide ((Walk.cons h q).getVert 1 = x + 1) = false :=
              decide_eq_false (by simp)
            change toPath (decide ((Walk.cons h q).getVert 1 = x + 1)) = _
            rw [hget]; dsimp only [toPath]; rw [hasseMonoRooted_succ]
            exact consRootedSimplePath_congr _ h
              (eq_hasseMonoRooted_aux (.inr rfl) k x (x + (-1)) rfl
                ⟨u, ⟨q, hp.of_cons, Nat.succ.inj hlen⟩⟩ hx_not).symm _ hx_not }
  rw [sawCount_def, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The $2$-way infinite path `SimpleGraph.hasse ℤ` has connective constant $1$. -/
theorem connectiveConstant_hasse_int : (connectiveConstant (hasse ℤ)) = 1 := by
  let _ : (hasse ℤ).LocallyFinite := fun v ↦
    (((Set.finite_singleton (v + 1)).insert (v - 1)).subset fun w hw ↦ by
      rcases adj_hasse_int_iff.mp hw with h | h <;> simp <;> omega).fintype
  have htend := (tendsto_sawCount_rpow_connectiveConstant_of_isVertexTransitive
    isVertexTransitive_hasse_int (0 : ℤ)).2.1
  have htend_one : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n : ℝ)⁻¹) Filter.atTop (𝓝 1) := by
    rw [← Real.rpow_zero 2]
    exact (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hev : (fun n : ℕ ↦ ((sawCount (hasse ℤ)) 0 n : ℝ) ^ (n : ℝ)⁻¹) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ (2 : ℝ) ^ (n : ℝ)⁻¹ :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only; rw [sawCount_hasse_int 0 hn]; norm_num⟩
  exact tendsto_nhds_unique htend (htend_one.congr' hev.symm)

/-- The connective constant of `SimpleGraph.hasse ℤ` is strictly smaller than the golden ratio. -/
theorem connectiveConstant_hasse_int_lt_goldenRatio :
    (connectiveConstant (hasse ℤ)) < Real.goldenRatio := by
  rw [connectiveConstant_hasse_int]; exact Real.one_lt_goldenRatio

/-- The $2$-way infinite path `SimpleGraph.hasse ℤ` is connected, $2$-ended, and vertex-transitive,
yet has connective constant strictly less than `Real.goldenRatio`, witnessing that degree at least
$3$ is required in the $2$-ended golden mean lower bound. -/
theorem exists_counterexample_muphi :
    (hasse ℤ).Connected ∧ (hasse ℤ).endCount = 2 ∧ (hasse ℤ).IsVertexTransitive ∧
      (connectiveConstant (hasse ℤ)) < Real.goldenRatio :=
  ⟨⟨preconnected_hasse_of_succOrder ℤ⟩, endCount_hasse_int, isVertexTransitive_hasse_int,
    connectiveConstant_hasse_int_lt_goldenRatio⟩

end HasseIntBenchmark

/-! ### 4. Skew-Difference-Invariant Functions -/

section SkewDiffInvariant

variable {V : Type*}

/-- A function $g \colon V \to \mathbb{R}$ on a simple graph $G$ is **skew-difference-invariant**
if every graph automorphism $z \in \mathrm{Aut}(G)$ preserves all pairwise differences of $g$ up to
a global sign $\sigma(z) \in \{1, -1\}$. -/
def IsSkewDiffInvariant (G : SimpleGraph V) (g : V → ℝ) : Prop :=
  ∀ z : G ≃g G, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ u v : V, g (z v) - g (z u) = σ * (g v - g u)

/-- Definitional expansion of `SimpleGraph.IsSkewDiffInvariant`. -/
theorem isSkewDiffInvariant_def (G : SimpleGraph V) (g : V → ℝ) :
    (IsSkewDiffInvariant G) g =
      ∀ z : G ≃g G, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ u v : V, g (z v) - g (z u) = σ * (g v - g u) := rfl

@[simp, grind =]
theorem isSkewDiffInvariant_iff {G : SimpleGraph V} {g : V → ℝ} :
    (IsSkewDiffInvariant G) g ↔
      ∀ z : G ≃g G, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ u v : V, g (z v) - g (z u) = σ * (g v - g u) := Iff.rfl

/-- Every automorphism of $G$ preserves absolute pairwise differences of a
skew-difference-invariant function. -/
theorem IsSkewDiffInvariant.abs_sub_eq {G : SimpleGraph V} {g : V → ℝ}
    (h : (IsSkewDiffInvariant G) g) (z : G ≃g G) (u v : V) :
    |g (z v) - g (z u)| = |g v - g u| := by
  obtain ⟨σ, hσ, hdiff⟩ := h z
  rw [hdiff u v, abs_mul]; rcases hσ with rfl | rfl <;> simp

/-- Negating a skew-difference-invariant function preserves `SimpleGraph.IsSkewDiffInvariant`. -/
theorem IsSkewDiffInvariant.neg {G : SimpleGraph V} {g : V → ℝ}
    (h : (IsSkewDiffInvariant G) g) : (IsSkewDiffInvariant G) (-g) := fun z ↦ by
  obtain ⟨σ, hσ, hdiff⟩ := h z
  exact ⟨σ, hσ, fun u v ↦ by simp only [Pi.neg_apply]; linear_combination -hdiff u v⟩

/-- Scaling a skew-difference-invariant function by a real constant preserves
`SimpleGraph.IsSkewDiffInvariant`. -/
theorem IsSkewDiffInvariant.smul {G : SimpleGraph V} {g : V → ℝ}
    (h : (IsSkewDiffInvariant G) g) (c : ℝ) : (IsSkewDiffInvariant G) (c • g) := fun z ↦ by
  obtain ⟨σ, hσ, hdiff⟩ := h z
  exact ⟨σ, hσ, fun u v ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hdiff u v⟩

end SkewDiffInvariant

/-! ### 5. Grimmett and Li's Golden Mean Theorem -/

section GoldenMeanBound

variable {V : Type*}

private lemma goldenRatio_pow_le_fib_add_two :
    ∀ k : ℕ, Real.goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ) := by
  suffices hpair : ∀ k : ℕ, Real.goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ) ∧
      Real.goldenRatio ^ (k + 1) ≤ (Nat.fib (k + 3) : ℝ) from fun k ↦ (hpair k).1
  intro k; induction k with
  | zero =>
    exact ⟨by norm_num, by
      rw [pow_one, show (Nat.fib 3 : ℝ) = 2 by norm_num]; exact Real.goldenRatio_lt_two.le⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hfib : (Nat.fib (k + 4) : ℝ) = (Nat.fib (k + 3) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
      have hn : Nat.fib ((k + 2) + 2) = Nat.fib (k + 2) + Nat.fib ((k + 2) + 1) := Nat.fib_add_two
      exact_mod_cast hn.trans (Nat.add_comm _ _)
    calc Real.goldenRatio ^ (k + 2)
        = Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by
          rw [pow_add, Real.goldenRatio_sq]; ring
      _ ≤ (Nat.fib (k + 3) : ℝ) + (Nat.fib (k + 2) : ℝ) := add_le_add ih.2 ih.1
      _ = (Nat.fib (k + 4) : ℝ) := hfib.symm

private def count3a : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | m + 2 => 2 * count3a (m + 1) + 2 * count3a m

private lemma half_goldenRatio_even_pow_le_count3a :
    ∀ m : ℕ, (1 / 2 : ℝ) * Real.goldenRatio ^ (2 * m) ≤ (count3a m : ℝ) := by
  suffices hpair : ∀ m : ℕ, (1 / 2 : ℝ) * Real.goldenRatio ^ (2 * m) ≤ (count3a m : ℝ) ∧
      (1 / 2 : ℝ) * Real.goldenRatio ^ (2 * (m + 1)) ≤ (count3a (m + 1) : ℝ) from
    fun m ↦ (hpair m).1
  intro m; induction m with
  | zero =>
    refine ⟨by simp [count3a]; norm_num, ?_⟩
    simp only [Nat.zero_add, Nat.mul_one, count3a, Nat.cast_ofNat, Real.goldenRatio_sq]
    linarith [Real.goldenRatio_lt_two]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hphi4 : (1 / 2 : ℝ) * Real.goldenRatio ^ 4 ≤ Real.goldenRatio ^ 2 + 1 := by
      have h4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
        calc Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 := by ring
          _ = (Real.goldenRatio + 1) ^ 2 := by rw [Real.goldenRatio_sq]
          _ = Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1 := by ring
          _ = 3 * Real.goldenRatio + 2 := by rw [Real.goldenRatio_sq]; ring
      rw [h4, Real.goldenRatio_sq]; linarith [Real.goldenRatio_lt_two]
    calc (1 / 2 : ℝ) * Real.goldenRatio ^ (2 * (m + 2))
        = Real.goldenRatio ^ (2 * m) * ((1 / 2 : ℝ) * Real.goldenRatio ^ 4) := by ring
      _ ≤ Real.goldenRatio ^ (2 * m) * (Real.goldenRatio ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left hphi4 (pow_nonneg Real.goldenRatio_pos.le _)
      _ = 2 * ((1 / 2 : ℝ) * Real.goldenRatio ^ (2 * (m + 1))) +
            2 * ((1 / 2 : ℝ) * Real.goldenRatio ^ (2 * m)) := by ring
      _ ≤ 2 * (count3a (m + 1) : ℝ) + 2 * (count3a m : ℝ) := by linarith [ih.1, ih.2]
      _ = (count3a (m + 2) : ℝ) := by simp [count3a]

private lemma finset_card_le_sawCount {G : SimpleGraph V} [G.LocallyFinite] {v : V} {n : ℕ}
    (S : Finset (G.RootedSimplePath v n)) : S.card ≤ (sawCount G) v n := by
  classical
  let _ : Fintype (G.RootedSimplePath v n) := Fintype.ofFinite _
  rw [sawCount_def, Nat.card_eq_fintype_card]; exact S.card_le_univ

private lemma nil_singleton_g_le {G : SimpleGraph V} (g : V → ℝ) (x : V) :
    ∀ p ∈ ({nilRootedSimplePath G x} : Finset _), ∀ z ∈ p.2.1.support, g x ≤ g z :=
  fun _ hp z hz ↦ by
    rcases Finset.mem_singleton.mp hp with rfl
    exact (by simpa [nilRootedSimplePath] using hz : z = x) ▸ le_rfl

private lemma card_filter_neighborFinset_iso_iff {G : SimpleGraph V} [G.LocallyFinite]
    (z : G ≃g G) (o : V) (P Q : ℝ → Prop) [DecidablePred P] [DecidablePred Q] (g : V → ℝ)
    (hiff : ∀ u : V, P (g (z u) - g (z o)) ↔ Q (g u - g o)) :
    ((G.neighborFinset (z o)).filter (fun y ↦ P (g y - g (z o)))).card =
      ((G.neighborFinset o).filter (fun u ↦ Q (g u - g o))).card := by
  refine Finset.card_bij (fun y _ ↦ z.symm y) ?_ (fun _ _ _ _ h ↦ z.symm.injective h) ?_
  · intro y hy
    rw [Finset.mem_filter, mem_neighborFinset] at hy ⊢
    refine ⟨by have h := z.symm.map_rel_iff.mpr hy.1; rwa [z.symm_apply_apply] at h, ?_⟩
    exact (hiff (z.symm y)).mp (by simpa [z.apply_symm_apply] using hy.2)
  · intro u hu
    rw [Finset.mem_filter, mem_neighborFinset] at hu
    exact ⟨z u, Finset.mem_filter.mpr
      ⟨(mem_neighborFinset G _ _).mpr (z.map_rel_iff.mpr hu.1), (hiff u).mpr hu.2⟩,
      z.symm_apply_apply u⟩

private lemma exists_neighbor_sub_ne_zero {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) {g : V → ℝ}
    (hnonconst : ∃ x y : V, g x ≠ g y) (hskew : (IsSkewDiffInvariant G) g) (o : V) :
    ∃ u ∈ G.neighborFinset o, g u - g o ≠ 0 := by
  by_contra hall; push Not at hall
  have hadj_eq : ∀ {a b : V}, G.Adj a b → g a = g b := fun {a b} hab ↦ by
    obtain ⟨z, rfl⟩ := hvt o a
    have hmem : z.symm b ∈ G.neighborFinset o := by
      rw [mem_neighborFinset]; have h := z.symm.map_rel_iff.mpr hab; rwa [z.symm_apply_apply] at h
    have habs := (IsSkewDiffInvariant.abs_sub_eq hskew) z o (z.symm b)
    rw [z.apply_symm_apply, hall _ hmem, abs_zero] at habs
    linarith [abs_eq_zero.mp habs]
  obtain ⟨x, y, hxy⟩ := hnonconst; obtain ⟨w⟩ := hconn.preconnected x y
  have hwalk_eq : ∀ {a b : V} (p : G.Walk a b), g a = g b := by
    intro a b p; induction p with | nil => rfl | cons h _ ih => exact (hadj_eq h).trans ih
  exact hxy (hwalk_eq w)

/-- Case 1 ($p \ge 2$): two distinct strictly $g$-increasing neighbours at every vertex. -/
private lemma goldenRatio_le_of_two_pos {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (v₀ : V) (g : V → ℝ)
    (htwo : ∀ x : V, ∃ y₀ y₁ : V, y₀ ≠ y₁ ∧ G.Adj x y₀ ∧ g x < g y₀ ∧ G.Adj x y₁ ∧ g x < g y₁) :
    Real.goldenRatio ≤ (connectiveConstant G) := by
  have hbuild : ∀ (n : ℕ) (x : V), ∃ S : Finset (G.RootedSimplePath x n),
      S.card = 2 ^ n ∧ ∀ p ∈ S, ∀ z ∈ p.2.1.support, g x ≤ g z := by
    intro n; induction n with
    | zero => exact fun x ↦ ⟨{nilRootedSimplePath G x}, by simp, nil_singleton_g_le g x⟩
    | succ n ih =>
      intro x
      obtain ⟨y₀, y₁, hne, ha₀, hi₀, ha₁, hi₁⟩ := htwo x
      obtain ⟨S₀, hc₀, hs₀⟩ := ih y₀; obtain ⟨S₁, hc₁, hs₁⟩ := ih y₁
      have hv₀ : ∀ p ∈ S₀, x ∉ p.2.1.support := fun p hp hx ↦ hi₀.not_ge (hs₀ p hp x hx)
      have hv₁ : ∀ p ∈ S₁, x ∉ p.2.1.support := fun p hp hx ↦ hi₁.not_ge (hs₁ p hp x hx)
      have hdisj := disjoint_pushStep_of_ne ha₀ ha₁ hne (hv₁ := hv₀) (hv₂ := hv₁)
      refine ⟨(pushStep ha₀ S₀ hv₀).disjUnion (pushStep ha₁ S₁ hv₁) hdisj,
        by rw [Finset.card_disjUnion, card_pushStep, card_pushStep, hc₀, hc₁]; ring,
        fun q hq z hz ↦ ?_⟩
      rcases Finset.mem_disjUnion.mp hq with hq₀ | hq₁
      · rcases support_of_mem_pushStep hq₀ hz with rfl | ⟨p, hp, hzp⟩
        · exact le_rfl
        · exact hi₀.le.trans (hs₀ p hp z hzp)
      · rcases support_of_mem_pushStep hq₁ hz with rfl | ⟨p, hp, hzp⟩
        · exact le_rfl
        · exact hi₁.le.trans (hs₁ p hp z hzp)
  refine Real.goldenRatio_lt_two.le.trans
    (le_connectiveConstant_of_sawCount hvt v₀ zero_lt_one (by norm_num) fun n _ ↦ ?_)
  obtain ⟨S, hc, _⟩ := hbuild n v₀; rw [one_mul]; exact_mod_cast hc ▸ finset_card_le_sawCount S

/-- Case 2 ($p = 1, z_0 \ge 1$): one strictly $g$-increasing and one $g$-level neighbour. -/
private lemma goldenRatio_le_of_up_and_lvl {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (v₀ : V) (g : V → ℝ)
    (hup : ∀ x : V, ∃ y : V, G.Adj x y ∧ g x < g y)
    (hlvl : ∀ x : V, ∃ y : V, G.Adj x y ∧ g y = g x) :
    Real.goldenRatio ≤ (connectiveConstant G) := by
  have hbuild : ∀ n : ℕ,
      (∀ x : V, ∃ S : Finset (G.RootedSimplePath x n),
        S.card = Nat.fib (n + 2) ∧ ∀ p ∈ S, ∀ z ∈ p.2.1.support, g x ≤ g z) ∧
      (∀ x : V, ∃ S : Finset (G.RootedSimplePath x (n + 1)),
        S.card = Nat.fib (n + 3) ∧ ∀ p ∈ S, ∀ z ∈ p.2.1.support, g x ≤ g z) := by
    intro n; induction n with
    | zero =>
      refine ⟨fun x ↦ ⟨{nilRootedSimplePath G x}, by norm_num, nil_singleton_g_le g x⟩, fun x ↦ ?_⟩
      obtain ⟨yu, hau, hiu⟩ := hup x; obtain ⟨yl, hal, hel⟩ := hlvl x
      have hvu : ∀ p ∈ ({nilRootedSimplePath G yu} : Finset _), x ∉ p.2.1.support :=
        fun _ hp hx ↦ by
          rcases Finset.mem_singleton.mp hp with rfl
          exact hau.ne (by simpa [nilRootedSimplePath] using hx)
      have hvl : ∀ p ∈ ({nilRootedSimplePath G yl} : Finset _), x ∉ p.2.1.support :=
        fun _ hp hx ↦ by
          rcases Finset.mem_singleton.mp hp with rfl
          exact hal.ne (by simpa [nilRootedSimplePath] using hx)
      have hd := disjoint_pushStep_of_ne hau hal (fun h ↦ by linarith [h ▸ hiu, hel])
        (hv₁ := hvu) (hv₂ := hvl)
      refine ⟨(pushStep hau {nilRootedSimplePath G yu} hvu).disjUnion
          (pushStep hal {nilRootedSimplePath G yl} hvl) hd,
        by rw [Finset.card_disjUnion, card_pushStep, card_pushStep]; norm_num, fun q hq z hz ↦ ?_⟩
      rcases Finset.mem_disjUnion.mp hq with hq₁ | hq₂
      · rcases support_of_mem_pushStep hq₁ hz with rfl | ⟨_, hp, hzp⟩
        · exact le_rfl
        · exact hiu.le.trans (nil_singleton_g_le g yu _ hp z hzp)
      · rcases support_of_mem_pushStep hq₂ hz with rfl | ⟨_, hp, hzp⟩
        · exact le_rfl
        · exact hel.ge.trans (nil_singleton_g_le g yl _ hp z hzp)
    | succ n ih =>
      refine ⟨ih.2, fun x ↦ ?_⟩
      obtain ⟨yu, hau, hiu⟩ := hup x; obtain ⟨yl, hal, hel⟩ := hlvl x
      obtain ⟨yul, haul, hiul⟩ := hup yl
      obtain ⟨S₁, hc₁, hs₁⟩ := ih.2 yu; obtain ⟨S₀, hc₀, hs₀⟩ := ih.1 yul
      have hv₁ : ∀ p ∈ S₁, x ∉ p.2.1.support := fun p hp hx ↦ hiu.not_ge (hs₁ p hp x hx)
      have hyl₀ : ∀ p ∈ S₀, yl ∉ p.2.1.support := fun p hp hl ↦ hiul.not_ge (hs₀ p hp yl hl)
      have hx₀ : ∀ p ∈ S₀, x ∉ p.2.1.support := fun p hp hx ↦ by linarith [hs₀ p hp x hx]
      have hd : Disjoint (pushStep hau S₁ hv₁) (pushStep2 hal haul S₀ hyl₀ hx₀) :=
        disjoint_pushStep_of_ne hau hal (fun h ↦ by linarith [h ▸ hiu, hel])
      refine ⟨(pushStep hau S₁ hv₁).disjUnion (pushStep2 hal haul S₀ hyl₀ hx₀) hd, ?_,
        fun q hq z hz ↦ ?_⟩
      · rw [Finset.card_disjUnion, card_pushStep, card_pushStep2, hc₁, hc₀]
        have hfib : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) :=
          @Nat.fib_add_two (n + 2)
        omega
      · rcases Finset.mem_disjUnion.mp hq with hq₁ | hq₂
        · rcases support_of_mem_pushStep hq₁ hz with rfl | ⟨p, hp, hzp⟩
          · exact le_rfl
          · exact hiu.le.trans (hs₁ p hp z hzp)
        · rcases support_of_mem_pushStep2 hq₂ hz with rfl | rfl | ⟨p, hp, hzp⟩
          · exact le_rfl
          · exact hel.ge
          · linarith [hs₀ p hp z hzp]
  refine le_connectiveConstant_of_sawCount hvt v₀ zero_lt_one Real.goldenRatio_pos.le fun n _ ↦ ?_
  obtain ⟨S, hc, _⟩ := (hbuild n).1 v₀
  rw [one_mul]; exact (goldenRatio_pow_le_fib_add_two n).trans
    (by exact_mod_cast hc ▸ finset_card_le_sawCount S)

/-- Subcase 3a: difference $a \in (0, c)$ of multiplicity at least $2$, yielding two length-$2$
blocks and two length-$4$ blocks from every $y \in V^-$. -/
private lemma goldenRatio_le_of_double_a {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) {IsVPlus IsVMinus : V → Prop} {y₀ : V} (hy₀ : IsVMinus y₀)
    {g : V → ℝ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hupC : ∀ {u : V}, IsVPlus u → ∃ w : V, G.Adj u w ∧ g w = g u + c ∧ IsVMinus w)
    (hplus_a : ∀ {y : V}, IsVMinus y → ∃ u₀ u₁ : V, u₀ ≠ u₁ ∧
      (G.Adj y u₀ ∧ g u₀ = g y + a ∧ IsVPlus u₀) ∧
      (G.Adj y u₁ ∧ g u₁ = g y + a ∧ IsVPlus u₁))
    (hminus_a : ∀ {u : V} (y : V), IsVPlus u →
      ∃ y' : V, y' ≠ y ∧ G.Adj u y' ∧ g y' = g u - a ∧ IsVMinus y') :
    Real.goldenRatio ≤ (connectiveConstant G) := by
  have hshort : ∀ (k : ℕ) (y u : V) (hay : G.Adj y u) (hgu : g u = g y + a) (hu : IsVPlus u)
      (hrec : ∀ z : V, IsVMinus z → ∃ S : Finset (G.RootedSimplePath z (2 * k)),
        S.card = count3a k ∧ ∀ p ∈ S, ∀ v ∈ p.2.1.support, g z ≤ g v),
      ∃ T : Finset (G.RootedSimplePath y (2 * (k + 1))),
        T.card = count3a k ∧ (∀ q ∈ T, q.2.1.getVert 1 = u) ∧
        (∀ q ∈ T, g (q.2.1.getVert 2) = g y + a + c) ∧
        (∀ q ∈ T, ∀ z ∈ q.2.1.support, g y ≤ g z) := by
    intro k y u hay hgu hu hrec
    obtain ⟨w, haw, hgw, hmw⟩ := hupC hu; obtain ⟨S, hcS, hsS⟩ := hrec w hmw
    have hnu : ∀ p ∈ S, u ∉ p.2.1.support := fun p hp hm ↦ by linarith [hsS p hp u hm]
    have hny : ∀ p ∈ S, y ∉ p.2.1.support := fun p hp hm ↦ by linarith [hsS p hp y hm]
    refine ⟨pushStep2 hay haw S hnu hny, by rw [card_pushStep2, hcS],
      fun _ hq ↦ getVert_one_of_mem_pushStep2 hq,
      fun _ hq ↦ by rw [getVert_two_of_mem_pushStep2 hq, hgw, hgu], fun _ hq z hz ↦ ?_⟩
    rcases support_of_mem_pushStep2 hq hz with rfl | rfl | ⟨p, hp, hzp⟩
    · exact le_rfl
    · linarith
    · linarith [hsS p hp z hzp]
  have hlong : ∀ (k : ℕ) (y u : V) (hay : G.Adj y u) (hgu : g u = g y + a) (hu : IsVPlus u)
      (hrec : ∀ z : V, IsVMinus z → ∃ S : Finset (G.RootedSimplePath z (2 * k)),
        S.card = count3a k ∧ ∀ p ∈ S, ∀ v ∈ p.2.1.support, g z ≤ g v),
      ∃ T : Finset (G.RootedSimplePath y (2 * (k + 2))),
        T.card = count3a k ∧ (∀ q ∈ T, q.2.1.getVert 1 = u) ∧
        (∀ q ∈ T, g (q.2.1.getVert 2) = g y) ∧
        (∀ q ∈ T, ∀ z ∈ q.2.1.support, g y ≤ g z) := by
    intro k y u hay hgu hu hrec
    obtain ⟨y', hy'ne, hay', hgy', hmy'⟩ := hminus_a y hu
    obtain ⟨v₀, v₁, hvne, ⟨hav₀, hgv₀, hpv₀⟩, ⟨hav₁, hgv₁, hpv₁⟩⟩ := hplus_a hmy'
    obtain ⟨u', hu'ne, hau', hgu', hpu'⟩ :
        ∃ u' : V, u' ≠ u ∧ G.Adj y' u' ∧ g u' = g y' + a ∧ IsVPlus u' := by
      by_cases h0 : v₀ = u
      · exact ⟨v₁, fun h1 ↦ hvne (h0.trans h1.symm), hav₁, hgv₁, hpv₁⟩
      · exact ⟨v₀, h0, hav₀, hgv₀, hpv₀⟩
    obtain ⟨w, haw, hgw, hmw⟩ := hupC hpu'; obtain ⟨S, hcS, hsS⟩ := hrec w hmw
    have hnu' : ∀ p ∈ S, u' ∉ p.2.1.support := fun p hp hm ↦ by linarith [hsS p hp u' hm]
    have hny' : ∀ p ∈ S, y' ∉ p.2.1.support := fun p hp hm ↦ by linarith [hsS p hp y' hm]
    let M := pushStep2 hau' haw S hnu' hny'
    have hnu_M : ∀ q ∈ M, u ∉ q.2.1.support := fun q hq hm ↦ by
      rcases support_of_mem_pushStep2 hq hm with heq | heq | ⟨p, hp, hzp⟩
      · linarith [congrArg g heq]
      · exact hu'ne heq.symm
      · linarith [hsS p hp u hzp]
    have hny_M : ∀ q ∈ M, y ∉ q.2.1.support := fun q hq hm ↦ by
      rcases support_of_mem_pushStep2 hq hm with heq | heq | ⟨p, hp, hzp⟩
      · exact hy'ne heq.symm
      · linarith [congrArg g heq]
      · linarith [hsS p hp y hzp]
    refine ⟨pushStep2 hay hay' M hnu_M hny_M, by rw [card_pushStep2, card_pushStep2, hcS],
      fun _ hq ↦ getVert_one_of_mem_pushStep2 hq,
      fun _ hq ↦ by rw [getVert_two_of_mem_pushStep2 hq, hgy', hgu]; ring, fun _ hq z hz ↦ ?_⟩
    rcases support_of_mem_pushStep2 hq hz with rfl | rfl | ⟨q', hq', hzq'⟩
    · exact le_rfl
    · linarith
    · rcases support_of_mem_pushStep2 hq' hzq' with rfl | rfl | ⟨p, hp, hzp⟩
      · linarith
      · linarith
      · linarith [hsS p hp z hzp]
  have hbuild : ∀ m : ℕ,
      (∀ (y : V), IsVMinus y → ∃ S : Finset (G.RootedSimplePath y (2 * m)),
        S.card = count3a m ∧ ∀ p ∈ S, ∀ z ∈ p.2.1.support, g y ≤ g z) ∧
      (∀ (y : V), IsVMinus y → ∃ S : Finset (G.RootedSimplePath y (2 * (m + 1))),
        S.card = count3a (m + 1) ∧ ∀ p ∈ S, ∀ z ∈ p.2.1.support, g y ≤ g z) := by
    intro m; induction m with
    | zero =>
      have h0 : ∀ (y : V), IsVMinus y → ∃ S : Finset (G.RootedSimplePath y 0),
          S.card = count3a 0 ∧ ∀ p ∈ S, ∀ z ∈ p.2.1.support, g y ≤ g z := fun y _ ↦
        ⟨{nilRootedSimplePath G y}, rfl, nil_singleton_g_le g y⟩
      refine ⟨h0, fun y hy ↦ ?_⟩
      obtain ⟨u₀, u₁, hne, ⟨ha₀, hg₀, hp₀⟩, ⟨ha₁, hg₁, hp₁⟩⟩ := hplus_a hy
      obtain ⟨T₀, hc₀, hg1₀, _, hs₀⟩ := hshort 0 y u₀ ha₀ hg₀ hp₀ h0
      obtain ⟨T₁, hc₁, hg1₁, _, hs₁⟩ := hshort 0 y u₁ ha₁ hg₁ hp₁ h0
      have hd : Disjoint T₀ T₁ := Finset.disjoint_left.mpr fun q h₀ h₁ ↦
        hne ((hg1₀ q h₀).symm.trans (hg1₁ q h₁))
      exact ⟨T₀.disjUnion T₁ hd, by rw [Finset.card_disjUnion, hc₀, hc₁]; rfl, fun q hq z hz ↦
        (Finset.mem_disjUnion.mp hq).elim (fun h ↦ hs₀ q h z hz) (fun h ↦ hs₁ q h z hz)⟩
    | succ m ih =>
      refine ⟨ih.2, fun y hy ↦ ?_⟩
      obtain ⟨u₀, u₁, hne, ⟨ha₀, hg₀, hp₀⟩, ⟨ha₁, hg₁, hp₁⟩⟩ := hplus_a hy
      obtain ⟨TS₀, hsc₀, hgs1₀, hgs2₀, hss₀⟩ := hshort (m + 1) y u₀ ha₀ hg₀ hp₀ ih.2
      obtain ⟨TS₁, hsc₁, hgs1₁, hgs2₁, hss₁⟩ := hshort (m + 1) y u₁ ha₁ hg₁ hp₁ ih.2
      obtain ⟨TL₀, hlc₀, hgl1₀, hgl2₀, hsl₀⟩ := hlong m y u₀ ha₀ hg₀ hp₀ ih.1
      obtain ⟨TL₁, hlc₁, hgl1₁, hgl2₁, hsl₁⟩ := hlong m y u₁ ha₁ hg₁ hp₁ ih.1
      have hdS : Disjoint TS₀ TS₁ := Finset.disjoint_left.mpr fun q h₀ h₁ ↦
        hne ((hgs1₀ q h₀).symm.trans (hgs1₁ q h₁))
      have hdL : Disjoint TL₀ TL₁ := Finset.disjoint_left.mpr fun q h₀ h₁ ↦
        hne ((hgl1₀ q h₀).symm.trans (hgl1₁ q h₁))
      let US := TS₀.disjUnion TS₁ hdS; let UL := TL₀.disjUnion TL₁ hdL
      have hdSL : Disjoint US UL := Finset.disjoint_left.mpr fun q hqS hqL ↦ by
        linarith [(Finset.mem_disjUnion.mp hqS).elim (hgs2₀ q) (hgs2₁ q),
          (Finset.mem_disjUnion.mp hqL).elim (hgl2₀ q) (hgl2₁ q)]
      refine ⟨US.disjUnion UL hdSL, ?_, fun q hq z hz ↦ ?_⟩
      · rw [Finset.card_disjUnion, Finset.card_disjUnion, Finset.card_disjUnion,
          hsc₀, hsc₁, hlc₀, hlc₁]; simp only [count3a]; ring
      · exact (Finset.mem_disjUnion.mp hq).elim
          (fun hs ↦ (Finset.mem_disjUnion.mp hs).elim
            (fun h ↦ hss₀ q h z hz) (fun h ↦ hss₁ q h z hz))
          (fun hl ↦ (Finset.mem_disjUnion.mp hl).elim
            (fun h ↦ hsl₀ q h z hz) (fun h ↦ hsl₁ q h z hz))
  refine le_connectiveConstant_of_even_sawCount hvt y₀ (by norm_num : (0 : ℝ) < 1 / 2)
    Real.goldenRatio_pos.le fun m _ ↦ ?_
  obtain ⟨S, hcS, _⟩ := (hbuild m).1 y₀ hy₀
  exact (half_goldenRatio_even_pow_le_count3a m).trans
    (by exact_mod_cast hcS ▸ finset_card_le_sawCount S)

/-- Subcase 3b: two distinct differences $0 < a < b < c$, yielding $\mathrm{fib}(2m + 1)$
alternating zigzag self-avoiding walks of length $2m$. -/
private lemma goldenRatio_le_of_distinct_ab {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) {IsVPlus IsVMinus : V → Prop}
    (hpart : ∀ x : V, IsVPlus x ∨ IsVMinus x)
    (hdisj_pm : ∀ x : V, ¬ (IsVPlus x ∧ IsVMinus x))
    {y₀ : V} (hy₀ : IsVMinus y₀) {g : V → ℝ} {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hupC : ∀ {u : V}, IsVPlus u → ∃ w : V, G.Adj u w ∧ g w = g u + c ∧ IsVMinus w)
    (hua : ∀ {y : V}, IsVMinus y → ∃ u : V, G.Adj y u ∧ g u = g y + a ∧ IsVPlus u)
    (hub : ∀ {y : V}, IsVMinus y → ∃ u : V, G.Adj y u ∧ g u = g y + b ∧ IsVPlus u)
    (hda : ∀ {u : V}, IsVPlus u → ∃ y : V, G.Adj u y ∧ g y = g u - a ∧ IsVMinus y) :
    Real.goldenRatio ≤ (connectiveConstant G) := by
  have hbuild : ∀ k : ℕ,
      (∀ (y : V), IsVMinus y → ∃ S : Finset (G.RootedSimplePath y (2 * k)),
        S.card = Nat.fib (2 * k + 1) ∧ ∀ p ∈ S, ∀ z ∈ p.2.1.support, g y ≤ g z) ∧
      (∀ (u : V), IsVPlus u → ∃ S : Finset (G.RootedSimplePath u (2 * k + 1)),
        S.card = Nat.fib (2 * k + 2) ∧ ∀ p ∈ S, ∀ z ∈ p.2.1.support,
          (IsVPlus z → g u ≤ g z) ∧ (IsVMinus z → g u - a ≤ g z)) := by
    intro k; induction k with
    | zero =>
      refine ⟨fun y _ ↦ ⟨{nilRootedSimplePath G y}, by norm_num, nil_singleton_g_le g y⟩,
        fun u hu ↦ ?_⟩
      obtain ⟨w, haw, hgw, hmw⟩ := hupC hu
      have hvu : ∀ p ∈ ({nilRootedSimplePath G w} : Finset _), u ∉ p.2.1.support := fun _ hp hm ↦ by
        rcases Finset.mem_singleton.mp hp with rfl
        exact haw.ne (by simpa [nilRootedSimplePath] using hm)
      refine ⟨pushStep haw {nilRootedSimplePath G w} hvu,
        by rw [card_pushStep]; norm_num, fun q hq z hz ↦ ?_⟩
      rcases support_of_mem_pushStep hq hz with rfl | ⟨_, hp, hzp⟩
      · exact ⟨fun _ ↦ le_rfl, fun hm ↦ False.elim (hdisj_pm z ⟨hu, hm⟩)⟩
      · rcases Finset.mem_singleton.mp hp with rfl
        have hzw : z = w := by simpa [nilRootedSimplePath] using hzp
        subst hzw
        exact ⟨fun hp' ↦ False.elim (hdisj_pm z ⟨hp', hmw⟩), fun _ ↦ by linarith⟩
    | succ k ih =>
      have hA_succ : ∀ (y : V), IsVMinus y →
          ∃ S : Finset (G.RootedSimplePath y (2 * (k + 1))),
            S.card = Nat.fib (2 * (k + 1) + 1) ∧ ∀ p ∈ S, ∀ z ∈ p.2.1.support, g y ≤ g z := by
        intro y hy
        obtain ⟨va, hava, hgva, hpva⟩ := hua hy; obtain ⟨wa, hawa, hgwa, hmwa⟩ := hupC hpva
        obtain ⟨vb, havb, hgvb, hpvb⟩ := hub hy
        obtain ⟨SA, hcA, hsA⟩ := ih.1 wa hmwa; obtain ⟨SB, hcB, hsB⟩ := ih.2 vb hpvb
        have hva₁ : ∀ p ∈ SA, va ∉ p.2.1.support := fun p hp hm ↦ by linarith [hsA p hp va hm]
        have hva₀ : ∀ p ∈ SA, y ∉ p.2.1.support := fun p hp hm ↦ by linarith [hsA p hp y hm]
        have hvb : ∀ p ∈ SB, y ∉ p.2.1.support := fun p hp hm ↦ by linarith [(hsB p hp y hm).2 hy]
        have hd : Disjoint (pushStep2 hava hawa SA hva₁ hva₀) (pushStep havb SB hvb) :=
          disjoint_pushStep_of_ne hava havb (fun heq ↦ by linarith [congrArg g heq])
        refine ⟨(pushStep2 hava hawa SA hva₁ hva₀).disjUnion (pushStep havb SB hvb) hd, ?_,
          fun q hq z hz ↦ ?_⟩
        · rw [Finset.card_disjUnion, card_pushStep2, card_pushStep, hcA, hcB]
          have hfib : Nat.fib (2 * (k + 1) + 1) =
              Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := @Nat.fib_add_two (2 * k + 1)
          omega
        · rcases Finset.mem_disjUnion.mp hq with hqA | hqB
          · rcases support_of_mem_pushStep2 hqA hz with rfl | rfl | ⟨p, hp, hzp⟩
            · exact le_rfl
            · linarith
            · linarith [hsA p hp z hzp]
          · rcases support_of_mem_pushStep hqB hz with rfl | ⟨p, hp, hzp⟩
            · exact le_rfl
            · exact (hpart z).elim (fun hp' ↦ by linarith [(hsB p hp z hzp).1 hp'])
                (fun hm' ↦ by linarith [(hsB p hp z hzp).2 hm'])
      refine ⟨hA_succ, fun u hu ↦ ?_⟩
      obtain ⟨wc, hawc, hgwc, hmwc⟩ := hupC hu
      obtain ⟨yd, hayd, hgyd, hmyd⟩ := hda hu; obtain ⟨vd, havd, hgvd, hpvd⟩ := hub hmyd
      obtain ⟨SA, hcA, hsA⟩ := hA_succ wc hmwc; obtain ⟨SB, hcB, hsB⟩ := ih.2 vd hpvd
      have hvc : ∀ p ∈ SA, u ∉ p.2.1.support := fun p hp hm ↦ by linarith [hsA p hp u hm]
      have hvd₁ : ∀ p ∈ SB, yd ∉ p.2.1.support := fun p hp hm ↦ by
        linarith [(hsB p hp yd hm).2 hmyd]
      have hvd₀ : ∀ p ∈ SB, u ∉ p.2.1.support := fun p hp hm ↦ by linarith [(hsB p hp u hm).1 hu]
      have hd : Disjoint (pushStep hawc SA hvc) (pushStep2 hayd havd SB hvd₁ hvd₀) :=
        disjoint_pushStep_of_ne hawc hayd (fun heq ↦ by linarith [congrArg g heq])
      refine ⟨(pushStep hawc SA hvc).disjUnion (pushStep2 hayd havd SB hvd₁ hvd₀) hd, ?_,
        fun q hq z hz ↦ ?_⟩
      · rw [Finset.card_disjUnion, card_pushStep, card_pushStep2, hcA, hcB]
        have hfib : Nat.fib (2 * (k + 1) + 2) =
            Nat.fib (2 * k + 2) + Nat.fib (2 * (k + 1) + 1) := @Nat.fib_add_two (2 * k + 2)
        omega
      · rcases Finset.mem_disjUnion.mp hq with hqC | hqD
        · rcases support_of_mem_pushStep hqC hz with rfl | ⟨p, hp, hzp⟩
          · exact ⟨fun _ ↦ le_rfl, fun hm ↦ False.elim (hdisj_pm z ⟨hu, hm⟩)⟩
          · exact ⟨fun _ ↦ by linarith [hsA p hp z hzp], fun _ ↦ by linarith [hsA p hp z hzp]⟩
        · rcases support_of_mem_pushStep2 hqD hz with rfl | rfl | ⟨p, hp, hzp⟩
          · exact ⟨fun _ ↦ le_rfl, fun hm ↦ False.elim (hdisj_pm z ⟨hu, hm⟩)⟩
          · exact ⟨fun hp' ↦ False.elim (hdisj_pm z ⟨hp', hmyd⟩), fun _ ↦ by linarith⟩
          · exact ⟨fun hzP ↦ by linarith [(hsB p hp z hzp).1 hzP],
              fun hzM ↦ by linarith [(hsB p hp z hzp).2 hzM]⟩
  refine le_connectiveConstant_of_even_sawCount hvt y₀
    (inv_pos.mpr Real.goldenRatio_pos) Real.goldenRatio_pos.le fun m hm ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨S, hcS, _⟩ := (hbuild (j + 1)).1 y₀ hy₀
  have hexp : (Real.goldenRatio)⁻¹ * Real.goldenRatio ^ (2 * (j + 1)) =
      Real.goldenRatio ^ (2 * j + 1) := by
    rw [show Real.goldenRatio ^ (2 * (j + 1)) =
      Real.goldenRatio * Real.goldenRatio ^ (2 * j + 1) by ring,
      ← mul_assoc, inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_mul]
  rw [hexp]
  have hfib := goldenRatio_pow_le_fib_add_two (2 * j + 1)
  rw [show (2 * j + 1) + 2 = 2 * (j + 1) + 1 by omega] at hfib
  exact hfib.trans (by exact_mod_cast hcS ▸ finset_card_le_sawCount S)

private lemma case_three_neg_lt_c [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {o u_pos : V} {g : V → ℝ} (hharm : G.IsHarmonic g) {negO : Finset V} (hq2 : 2 ≤ negO.card)
    (hnbr_part : G.neighborFinset o = insert u_pos negO) (hu_pos_gt : 0 < g u_pos - g o)
    (hnegO : ∀ w ∈ negO, g w - g o < 0) : ∀ w ∈ negO, g o - g w < g u_pos - g o := by
  have hu_not_neg : u_pos ∉ negO := fun hm ↦ by linarith [hnegO u_pos hm]
  have hsum_o : ∑ y ∈ G.neighborFinset o, (g y - g o) = 0 := by
    rw [Finset.sum_sub_distrib, ← hharm o, Finset.sum_const, nsmul_eq_mul,
      G.card_neighborFinset_eq_degree, sub_self]
  rw [hnbr_part, Finset.sum_insert hu_not_neg] at hsum_o
  have hsum_neg : ∑ w ∈ negO, (g o - g w) = g u_pos - g o := by
    have hneg : ∑ w ∈ negO, (g o - g w) = -∑ w ∈ negO, (g w - g o) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  intro w hw
  have herase_pos : 0 < ∑ w' ∈ negO.erase w, (g o - g w') :=
    Finset.sum_pos (fun w' hw' ↦ by linarith [hnegO w' (Finset.mem_of_mem_erase hw')])
      (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw]; omega))
  linarith [Finset.add_sum_erase negO (fun w' ↦ g o - g w') hw]

/-- Case 3 ($p = 1, z_0 = 0, q \ge 2$): bipartition $V = V^+ \sqcup V^-$ and dichotomy into
Subcase 3a (repeated step size) and Subcase 3b (pairwise distinct step sizes). -/
private lemma goldenRatio_le_of_case_three [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (o u_pos : V) {g : V → ℝ}
    (hharm : G.IsHarmonic g) (hskew : (IsSkewDiffInvariant G) g)
    (negO : Finset V) (hq2 : 2 ≤ negO.card)
    (hnbr_part : G.neighborFinset o = insert u_pos negO)
    (hu_pos_gt : 0 < g u_pos - g o) (hnegO : ∀ w ∈ negO, g w - g o < 0) :
    Real.goldenRatio ≤ (connectiveConstant G) := by
  classical
  let c : ℝ := g u_pos - g o
  have hc_pos : 0 < c := hu_pos_gt
  have hneg_lt_c : ∀ w ∈ negO, g o - g w < c :=
    case_three_neg_lt_c hharm hq2 hnbr_part hu_pos_gt hnegO
  have ho_profile : ∀ w ∈ G.neighborFinset o,
      (w = u_pos ∧ g w - g o = c) ∨ (-c < g w - g o ∧ g w - g o < 0) := fun w hw ↦ by
    rcases Finset.mem_insert.mp (hnbr_part ▸ hw) with rfl | hwn
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨by linarith [hneg_lt_c w hwn], hnegO w hwn⟩
  let IsVPlus (x : V) : Prop := ∃ z : G ≃g G, z o = x ∧ ∀ u v : V, g (z v) - g (z u) = g v - g u
  let IsVMinus (x : V) : Prop :=
    ∃ z : G ≃g G, z o = x ∧ ∀ u v : V, g (z v) - g (z u) = -(g v - g u)
  have hpart : ∀ x : V, IsVPlus x ∨ IsVMinus x := fun x ↦ by
    obtain ⟨z, hzo⟩ := hvt o x; obtain ⟨σ, hσ | hσ, hdiff⟩ := hskew z
    · subst hσ; exact Or.inl ⟨z, hzo, fun u v ↦ by simpa using hdiff u v⟩
    · subst hσ; exact Or.inr ⟨z, hzo, fun u v ↦ by linear_combination hdiff u v⟩
  have hplus_range : ∀ {x y : V}, IsVPlus x → G.Adj x y →
      g y - g x = c ∨ (-c < g y - g x ∧ g y - g x < 0) := by
    rintro x y ⟨z, rfl, hdiff⟩ hadj
    have hmem : z.symm y ∈ G.neighborFinset o := by
      rw [mem_neighborFinset]; have h := z.symm.map_rel_iff.mpr hadj; rwa [z.symm_apply_apply] at h
    have heq : g y - g (z o) = g (z.symm y) - g o := by
      have := hdiff o (z.symm y); rwa [z.apply_symm_apply] at this
    rw [heq]; exact (ho_profile _ hmem).imp (fun h ↦ h.2) id
  have hminus_range : ∀ {y x : V}, IsVMinus y → G.Adj y x →
      g x - g y = -c ∨ (0 < g x - g y ∧ g x - g y < c) := by
    rintro y x ⟨z, rfl, hdiff⟩ hadj
    have hmem : z.symm x ∈ G.neighborFinset o := by
      rw [mem_neighborFinset]; have h := z.symm.map_rel_iff.mpr hadj; rwa [z.symm_apply_apply] at h
    have heq : g x - g (z o) = -(g (z.symm x) - g o) := by
      have := hdiff o (z.symm x); rwa [z.apply_symm_apply] at this
    rw [heq]; rcases ho_profile _ hmem with ⟨_, hc'⟩ | ⟨hl, hr⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hu_pos_adj : G.Adj o u_pos :=
    (G.mem_neighborFinset o u_pos).mp (hnbr_part ▸ Finset.mem_insert_self _ _)
  have hdisj_pm : ∀ x : V, ¬ (IsVPlus x ∧ IsVMinus x) := by
    rintro x ⟨⟨z, rfl, hdiff⟩, hminus⟩
    rcases hminus_range hminus (z.map_rel_iff.mpr hu_pos_adj) with h1 | ⟨_, h2⟩ <;>
      linarith [hdiff o u_pos]
  have hto_plus : ∀ {y u : V}, IsVMinus y → G.Adj y u → 0 < g u - g y → g u - g y < c → IsVPlus u :=
    fun _ hadj hp hlt ↦ (hpart _).resolve_right fun hm ↦ by
      rcases hminus_range hm hadj.symm with h1 | ⟨h2, _⟩ <;> linarith
  have hto_minus : ∀ {u y : V}, IsVPlus u → G.Adj u y →
      (g y - g u = c ∨ (-c < g y - g u ∧ g y - g u < 0)) → IsVMinus y :=
    fun _ hadj hr ↦ (hpart _).resolve_left fun hp ↦ by
      rcases hplus_range hp hadj.symm with h1 | ⟨h2, h3⟩ <;> rcases hr with hc' | ⟨r1, r2⟩ <;>
        linarith
  have hupC : ∀ {u : V}, IsVPlus u → ∃ w : V, G.Adj u w ∧ g w = g u + c ∧ IsVMinus w := by
    rintro u ⟨z, rfl, hdiff⟩
    have hadj := z.map_rel_iff.mpr hu_pos_adj
    exact ⟨z u_pos, hadj, by linarith [hdiff o u_pos],
      hto_minus ⟨z, rfl, hdiff⟩ hadj (Or.inl (hdiff o u_pos))⟩
  obtain ⟨y₀, _, _, hy₀⟩ := hupC (⟨Iso.refl, rfl, fun _ _ ↦ rfl⟩ : IsVPlus o)
  have hcard_plus : ∀ {u : V}, IsVPlus u → ∀ d : ℝ,
      ((G.neighborFinset u).filter (fun y ↦ g y - g u = d)).card =
        ((G.neighborFinset o).filter (fun w ↦ g o - g w = -d)).card := by
    rintro u ⟨z, rfl, hdiff⟩ d
    exact card_filter_neighborFinset_iso_iff z o (· = d) (fun r ↦ -r = -d) g
      (fun w ↦ ⟨fun h ↦ by linarith [hdiff o w], fun h ↦ by linarith [hdiff o w]⟩) |>.trans
      (congrArg Finset.card (by ext w; simp [sub_eq_iff_eq_add]))
  have hcard_minus : ∀ {y : V}, IsVMinus y → ∀ d : ℝ,
      ((G.neighborFinset y).filter (fun u ↦ g u - g y = d)).card =
        ((G.neighborFinset o).filter (fun w ↦ g o - g w = d)).card := by
    rintro y ⟨z, rfl, hdiff⟩ d
    exact card_filter_neighborFinset_iso_iff z o (· = d) (fun r ↦ -r = d) g
      (fun w ↦ ⟨fun h ↦ by linarith [hdiff o w], fun h ↦ by linarith [hdiff o w]⟩) |>.trans
      (congrArg Finset.card (by ext w; simp only [Finset.mem_filter, neg_sub]))
  by_cases hmult : ∃ a : ℝ, 2 ≤ ((G.neighborFinset o).filter (fun w ↦ g o - g w = a)).card
  · obtain ⟨a, ha_card⟩ := hmult
    obtain ⟨w_a, hw_a⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 2) ha_card)
    have ha_bounds : 0 < a ∧ a < c := by
      rcases ho_profile w_a (Finset.mem_filter.mp hw_a).1 with ⟨_, hwa_c⟩ | ⟨h1, h2⟩
      · exfalso
        have hsub : (G.neighborFinset o).filter (fun w ↦ g o - g w = a) ⊆ {u_pos} := fun w hw ↦ by
          rcases ho_profile w (Finset.mem_filter.mp hw).1 with ⟨hwu, _⟩ | ⟨_, hlt⟩
          · exact Finset.mem_singleton.mpr hwu
          · linarith [(Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp hw_a).2, hwa_c]
        have := Finset.card_le_card hsub; simp at this; omega
      · have hwa := (Finset.mem_filter.mp hw_a).2
        exact ⟨by linarith, by linarith⟩
    refine goldenRatio_le_of_double_a hvt hy₀ ha_bounds.1 hc_pos hupC
      (fun {y} hy ↦ ?_) (fun {u} y hu ↦ ?_)
    · obtain ⟨u₀, hu₀, u₁, hu₁, hne⟩ := Finset.one_lt_card.mp
        (show 1 < ((G.neighborFinset y).filter (fun u ↦ g u - g y = a)).card by
          rw [hcard_minus hy a]; omega)
      have ha₀ := (G.mem_neighborFinset y u₀).mp (Finset.mem_filter.mp hu₀).1
      have hg₀ := (Finset.mem_filter.mp hu₀).2
      have ha₁ := (G.mem_neighborFinset y u₁).mp (Finset.mem_filter.mp hu₁).1
      have hg₁ := (Finset.mem_filter.mp hu₁).2
      exact ⟨u₀, u₁, hne,
        ⟨ha₀, by linarith, hto_plus hy ha₀ (by linarith) (by linarith)⟩,
        ⟨ha₁, by linarith, hto_plus hy ha₁ (by linarith) (by linarith)⟩⟩
    · obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp
        (show 1 < ((G.neighborFinset u).filter (fun y' ↦ g y' - g u = -a)).card by
          rw [hcard_plus hu (-a), neg_neg]; omega)
      have pick : ∀ y' ∈ (G.neighborFinset u).filter (fun y' ↦ g y' - g u = -a),
          G.Adj u y' ∧ g y' = g u - a ∧ IsVMinus y' := fun y' hy' ↦ by
        have hadj := (G.mem_neighborFinset u y').mp (Finset.mem_filter.mp hy').1
        have hg' := (Finset.mem_filter.mp hy').2
        exact ⟨hadj, by linarith,
          hto_minus hu hadj (Or.inr ⟨by linarith [ha_bounds.2], by linarith [ha_bounds.1]⟩)⟩
      by_cases hy₁_eq : y₁ = y
      · exact ⟨y₂, fun h ↦ hne (hy₁_eq.trans h.symm), pick y₂ hy₂⟩
      · exact ⟨y₁, hy₁_eq, pick y₁ hy₁⟩
  · push Not at hmult
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < negO.card)
    let d₁ : ℝ := g o - g w₁; let d₂ : ℝ := g o - g w₂
    have hw₁_nbr : w₁ ∈ G.neighborFinset o := hnbr_part ▸ Finset.mem_insert_of_mem hw₁
    have hw₂_nbr : w₂ ∈ G.neighborFinset o := hnbr_part ▸ Finset.mem_insert_of_mem hw₂
    have hd_ne : d₁ ≠ d₂ := fun heq ↦ by
      have hc2 : 1 < ((G.neighborFinset o).filter (fun w ↦ g o - g w = d₁)).card :=
        Finset.one_lt_card.mpr ⟨w₁, Finset.mem_filter.mpr ⟨hw₁_nbr, rfl⟩,
          w₂, Finset.mem_filter.mpr ⟨hw₂_nbr, heq.symm⟩, hw_ne⟩
      have := hmult d₁; omega
    let a : ℝ := min d₁ d₂; let b : ℝ := max d₁ d₂
    have ha_pos : 0 < a := lt_min (by linarith [hnegO w₁ hw₁]) (by linarith [hnegO w₂ hw₂])
    have hab : a < b := min_lt_max.mpr hd_ne
    have hb_lt_c : b < c := max_lt (hneg_lt_c w₁ hw₁) (hneg_lt_c w₂ hw₂)
    have hex_o : ∀ d : ℝ, (d = d₁ ∨ d = d₂) → ∃ w ∈ G.neighborFinset o, g o - g w = d := by
      rintro d (rfl | rfl)
      · exact ⟨w₁, hw₁_nbr, rfl⟩
      · exact ⟨w₂, hw₂_nbr, rfl⟩
    have step_minus : ∀ {d : ℝ}, 0 < d → d < c → (d = d₁ ∨ d = d₂) →
        ∀ {y : V}, IsVMinus y → ∃ u : V, G.Adj y u ∧ g u = g y + d ∧ IsVPlus u := by
      intro d hd_pos hd_lt hd_mem y hy
      obtain ⟨w, hw, hwd⟩ := hex_o d hd_mem
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
        rw [hcard_minus hy d]; exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hwd⟩⟩)
      have hadj := (G.mem_neighborFinset y u).mp (Finset.mem_filter.mp hu).1
      have hgu := (Finset.mem_filter.mp hu).2
      exact ⟨u, hadj, by linarith, hto_plus hy hadj (by linarith) (by linarith)⟩
    refine goldenRatio_le_of_distinct_ab hvt hpart hdisj_pm hy₀ ha_pos hab hc_pos hupC
      (step_minus ha_pos (hab.trans hb_lt_c) (min_choice d₁ d₂))
      (step_minus (ha_pos.trans hab) hb_lt_c (max_choice d₁ d₂)) (fun {u} hu ↦ ?_)
    obtain ⟨w, hw, hwa⟩ := hex_o a (min_choice d₁ d₂)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
      rw [hcard_plus hu (-a), neg_neg]
      exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hwa⟩⟩)
    have hadj := (G.mem_neighborFinset u y).mp (Finset.mem_filter.mp hy).1
    have hgy := (Finset.mem_filter.mp hy).2
    exact ⟨y, hadj, by linarith,
      hto_minus hu hadj (Or.inr ⟨by linarith [hab, hb_lt_c], by linarith⟩)⟩

private noncomputable def posNbrCount (G : SimpleGraph V) [G.LocallyFinite] (g : V → ℝ) (x : V) :
    ℕ := by
  classical exact ((G.neighborFinset x).filter (fun y ↦ 0 < g y - g x)).card

private noncomputable def negNbrCount (G : SimpleGraph V) [G.LocallyFinite] (g : V → ℝ) (x : V) :
    ℕ := by
  classical exact ((G.neighborFinset x).filter (fun y ↦ g y - g x < 0)).card

private lemma goldenRatio_le_connectiveConstant_of_pos_le_neg {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (o : V) {g : V → ℝ}
    (hharm : G.IsHarmonic g) (hnonconst : ∃ x y : V, g x ≠ g y)
    (hskew : (IsSkewDiffInvariant G) g) (hpleq : posNbrCount G g o ≤ negNbrCount G g o) :
    Real.goldenRatio ≤ (connectiveConstant G) := by
  classical
  let posAt (x : V) : Finset V := (G.neighborFinset x).filter (fun y ↦ 0 < g y - g x)
  let zeroAt (x : V) : Finset V := (G.neighborFinset x).filter (fun y ↦ g y - g x = 0)
  let negAt (x : V) : Finset V := (G.neighborFinset x).filter (fun y ↦ g y - g x < 0)
  have hpq_le : (posAt o).card ≤ (negAt o).card := by
    simpa [posNbrCount, negNbrCount, posAt, negAt] using hpleq
  obtain ⟨u_nz, hu_nz_mem, hu_nz⟩ := exists_neighbor_sub_ne_zero hconn hvt hnonconst hskew o
  have hpos_ne : (posAt o).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_le : ∀ u ∈ G.neighborFinset o, 0 ≤ -(g u - g o) := fun u hu ↦ by
      by_contra hlt
      have hm : u ∈ posAt o := Finset.mem_filter.mpr ⟨hu, by linarith⟩
      rw [hemp] at hm; simp at hm
    have hsum_neg : ∑ u ∈ G.neighborFinset o, -(g u - g o) = 0 := by
      rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← hharm o, Finset.sum_const,
        nsmul_eq_mul, G.card_neighborFinset_eq_degree, sub_self, neg_zero]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hall_le).mp hsum_neg u_nz hu_nz_mem
    exact hu_nz (by linarith)
  have hpart_card : (posAt o).card + (zeroAt o).card + (negAt o).card = G.degree o := by
    have h1 := Finset.card_filter_add_card_filter_not (s := G.neighborFinset o)
      (p := fun y ↦ 0 < g y - g o)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (G.neighborFinset o).filter (fun y ↦ ¬ 0 < g y - g o)) (p := fun y ↦ g y - g o = 0)
    have heq0 : ((G.neighborFinset o).filter (fun y ↦ ¬ 0 < g y - g o)).filter
        (fun y ↦ g y - g o = 0) = zeroAt o := by
      ext y; simp only [zeroAt, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by linarith⟩, h.2⟩⟩
    have heq_neg : ((G.neighborFinset o).filter (fun y ↦ ¬ 0 < g y - g o)).filter
        (fun y ↦ ¬ g y - g o = 0) = negAt o := by
      ext y; simp only [negAt, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, lt_of_le_of_ne (not_lt.mp h.1.2) h.2⟩,
        fun h ↦ ⟨⟨h.1, not_lt.mpr h.2.le⟩, h.2.ne⟩⟩
    rw [heq0, heq_neg] at h2
    change (posAt o).card + ((G.neighborFinset o).filter (fun y ↦ ¬ 0 < g y - g o)).card =
      (G.neighborFinset o).card at h1
    rw [← G.card_neighborFinset_eq_degree o]; omega
  have hp_pos : 1 ≤ (posAt o).card := Finset.card_pos.mpr hpos_ne
  have hdeg_o : 3 ≤ G.degree o := hdeg o
  have hcard_pos_at : ∀ x : V, (posAt x).card = (posAt o).card ∨
      (posAt x).card = (negAt o).card := fun x ↦ by
    obtain ⟨z, rfl⟩ := hvt o x; obtain ⟨σ, hσ | hσ, hdiff⟩ := hskew z
    · subst hσ; left
      exact card_filter_neighborFinset_iso_iff z o (0 < ·) (0 < ·) g
        fun u ↦ by rw [hdiff o u, one_mul]
    · subst hσ; right
      exact card_filter_neighborFinset_iso_iff z o (0 < ·) (· < 0) g
        fun u ↦ ⟨fun h ↦ by linarith [hdiff o u], fun h ↦ by linarith [hdiff o u]⟩
  have hcard_zero_at : ∀ x : V, (zeroAt x).card = (zeroAt o).card := fun x ↦ by
    obtain ⟨z, rfl⟩ := hvt o x; obtain ⟨σ, hσ, hdiff⟩ := hskew z
    exact card_filter_neighborFinset_iso_iff z o (· = 0) (· = 0) g fun u ↦ by
      rcases hσ with rfl | rfl <;>
        exact ⟨fun h ↦ by linarith [hdiff o u], fun h ↦ by linarith [hdiff o u]⟩
  by_cases hp2 : 2 ≤ (posAt o).card
  · refine goldenRatio_le_of_two_pos hvt o g fun x ↦ ?_
    obtain ⟨y₀, hy₀, y₁, hy₁, hne⟩ := Finset.one_lt_card.mp
      (show 1 < (posAt x).card by rcases hcard_pos_at x with h | h <;> omega)
    exact ⟨y₀, y₁, hne, (G.mem_neighborFinset x y₀).mp (Finset.mem_filter.mp hy₀).1,
      sub_pos.mp (Finset.mem_filter.mp hy₀).2,
      (G.mem_neighborFinset x y₁).mp (Finset.mem_filter.mp hy₁).1,
      sub_pos.mp (Finset.mem_filter.mp hy₁).2⟩
  · have hp1 : (posAt o).card = 1 := by omega
    by_cases hz1 : 1 ≤ (zeroAt o).card
    · refine goldenRatio_le_of_up_and_lvl hvt o g (fun x ↦ ?_) (fun x ↦ ?_)
      · obtain ⟨y, hy⟩ := Finset.card_pos.mp
          (show 0 < (posAt x).card by rcases hcard_pos_at x with h | h <;> omega)
        exact ⟨y, (G.mem_neighborFinset x y).mp (Finset.mem_filter.mp hy).1,
          sub_pos.mp (Finset.mem_filter.mp hy).2⟩
      · obtain ⟨y, hy⟩ := Finset.card_pos.mp
          (show 0 < (zeroAt x).card by rw [hcard_zero_at x]; omega)
        exact ⟨y, (G.mem_neighborFinset x y).mp (Finset.mem_filter.mp hy).1,
          sub_eq_zero.mp (Finset.mem_filter.mp hy).2⟩
    · have hz0 : (zeroAt o).card = 0 := by omega
      obtain ⟨u_pos, hu_pos_eq⟩ := Finset.card_eq_one.mp hp1
      have hu_pos_mem : u_pos ∈ posAt o := hu_pos_eq ▸ Finset.mem_singleton_self u_pos
      have hnbr_part : G.neighborFinset o = insert u_pos (negAt o) := by
        ext w; simp only [Finset.mem_insert]
        refine ⟨fun hw ↦ ?_, ?_⟩
        · rcases lt_trichotomy (g w - g o) 0 with hlt | heq | hgt
          · exact Or.inr (Finset.mem_filter.mpr ⟨hw, hlt⟩)
          · exfalso
            have hw0 : w ∈ zeroAt o := Finset.mem_filter.mpr ⟨hw, heq⟩
            rw [Finset.card_eq_zero.mp hz0] at hw0; simp at hw0
          · have hwp : w ∈ posAt o := Finset.mem_filter.mpr ⟨hw, hgt⟩
            rw [hu_pos_eq, Finset.mem_singleton] at hwp; exact Or.inl hwp
        · rintro (rfl | hw)
          · exact (Finset.mem_filter.mp hu_pos_mem).1
          · exact (Finset.mem_filter.mp hw).1
      exact goldenRatio_le_of_case_three hvt o u_pos hharm hskew (negAt o) (by omega) hnbr_part
        (Finset.mem_filter.mp hu_pos_mem).2 (fun w hw ↦ (Finset.mem_filter.mp hw).2)

/-- **Grimmett and Li's golden mean lower bound via skew-difference-invariant harmonic functions**:
if $G$ is a connected locally finite vertex-transitive graph in which every vertex has degree at
least $3$, and $G$ admits a non-constant harmonic function $g \colon V \to \mathbb{R}$ satisfying
`G.IsSkewDiffInvariant g`, then $\phi = \frac{1 + \sqrt{5}}{2} \le \mu(G)$. -/
theorem goldenRatio_le_connectiveConstant_of_isSkewDiffInvariant {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) {g : V → ℝ} (hharm : G.IsHarmonic g)
    (hnonconst : ∃ x y : V, g x ≠ g y) (hskew : (IsSkewDiffInvariant G) g) :
    Real.goldenRatio ≤ (connectiveConstant G) := by
  classical
  obtain ⟨o⟩ := hconn.nonempty
  by_cases hle : posNbrCount G g o ≤ negNbrCount G g o
  · exact goldenRatio_le_connectiveConstant_of_pos_le_neg hconn hvt hdeg o hharm hnonconst
      hskew hle
  · have hharm_neg : G.IsHarmonic (-g) := by
      have hsm := isHarmonic_smul (-1 : ℝ) hharm
      have heq : (-1 : ℝ) • g = -g := by ext x; simp
      rwa [heq] at hsm
    have hnonconst_neg : ∃ x y : V, (-g) x ≠ (-g) y := by
      obtain ⟨x, y, hxy⟩ := hnonconst
      exact ⟨x, y, fun h ↦ hxy (neg_injective h)⟩
    have hle_neg : posNbrCount G (-g) o ≤ negNbrCount G (-g) o := by
      have hp : posNbrCount G (-g) o = negNbrCount G g o := by
        simp only [posNbrCount, negNbrCount, Pi.neg_apply]
        congr 1; ext u; simp only [Finset.mem_filter]
        exact and_congr_right' ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hn : negNbrCount G (-g) o = posNbrCount G g o := by
        simp only [posNbrCount, negNbrCount, Pi.neg_apply]
        congr 1; ext u; simp only [Finset.mem_filter]
        exact and_congr_right' ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      omega
    exact goldenRatio_le_connectiveConstant_of_pos_le_neg hconn hvt hdeg o hharm_neg
      hnonconst_neg hskew.neg hle_neg

/-- Variant of `SimpleGraph.goldenRatio_le_connectiveConstant_of_isSkewDiffInvariant` assuming
at least one vertex of degree at least $3$ (which implies all vertices have degree at least $3$ by
vertex-transitivity). -/
theorem goldenRatio_le_connectiveConstant_of_exists_degree_ge_three {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (hdeg : ∃ v : V, 3 ≤ G.degree v) {g : V → ℝ} (hharm : G.IsHarmonic g)
    (hnonconst : ∃ x y : V, g x ≠ g y) (hskew : (IsSkewDiffInvariant G) g) :
    Real.goldenRatio ≤ (connectiveConstant G) := by
  obtain ⟨v₀, hv₀⟩ := hdeg
  refine goldenRatio_le_connectiveConstant_of_isSkewDiffInvariant hconn hvt (fun v ↦ ?_)
    hharm hnonconst hskew
  obtain ⟨z, rfl⟩ := hvt v₀ v
  rwa [z.degree_eq v₀]

end GoldenMeanBound

end Papers.arxiv_2304_13317
