module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dagur Asgeirsson, "Towards solid abelian groups: A formal proof of Nöbeling's theorem",
arXiv:2309.07252, https://arxiv.org/abs/2309.07252 (published in 15th International Conference on
Interactive Theorem Proving (ITP 2024), DOI: 10.4230/LIPIcs.ITP.2024.6). Original paper copyright
(c) 2023 Dagur Asgeirsson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Topology.Category.Profinite.Nobeling.Induction
public import Mathlib.Topology.Category.Profinite.Nobeling.Successor
public import Mathlib.Topology.Category.Profinite.Nobeling.ZeroLimit
public import Papers.arxiv_2309_07252.Preliminaries

/-!
# Transfinite Induction and Linear Independence of Good Products

This module formalizes Subsection 4.3 (`\ref{subsec_indep}`) and Subsection 5.2
(`\ref{subsec:ordinal}`) of `nobeling.tex` (`arXiv:2309.07252`),
proving by transfinite induction on ordinals (zero, limit, and successor cases) that the family
$\mathrm{ev}_S : E(S) \to \mathrm{LocallyConstant}\; S\; \mathbb{Z}$ (and hence into
$C(S, \mathbb{Z})$) is linearly independent for every closed subset
$S \subseteq \prod_{i \in I} \{0, 1\}$.

## Main declarations

- **Base case**:
  - `Papers.arxiv_2309_07252.ordinalPredicate_zero`: base case $Q(0)$ of the ordinal induction.
- **Limit case**:
  - `Papers.arxiv_2309_07252.eval_image_lt_ord`: Lemma `\label{eval_image}` — pulling back
    $\mathrm{ev}_{S_{\mu'}}(\{q < p\})$ along $\pi_{\mu'}^*$ gives $\mathrm{ev}_{S_\mu}(\{q < p\})$
    when $\mu' < \mu$ and every entry of $p$ is $< \mu'$.
  - `Papers.arxiv_2309_07252.goodProducts_limit_eq_iUnion`: Lemma `\label{Products.limitOrdinal}` —
    $E(S_\mu) = \bigcup_{\mu' < \mu} E(S_{\mu'})$ for a limit ordinal $\mu$.
  - `Papers.arxiv_2309_07252.eval_goodProducts_limit_eq_iUnion`: Lemma `\label{GoodProducts.union}`
    — $\mathrm{ev}_{S_\mu}(E(S_\mu)) =
      \bigcup_{\mu' < \mu} \pi_{\mu'}^*(\mathrm{ev}_{S_{\mu'}}(E(S_{\mu'})))$.
  - `Papers.arxiv_2309_07252.ordinalPredicate_limit`: limit induction step for $Q(\mu)$.
- **Successor case**:
  - `Papers.arxiv_2309_07252.isClosed_succSubset`,
    `Papers.arxiv_2309_07252.contained_succSubset`: Construction 1 — $S' = S_0 \cap \pi_\mu(S_1)$
    is closed and satisfies the inductive containment bound at $\mu$.
  - `Papers.arxiv_2309_07252.succDiffMap_apply`: Construction 2 — explicit formula
    $g(f)(x) = f(g_1(x)) - f(g_0(x))$ for the difference linear map $g = g_1^* - g_0^*$.
  - `Papers.arxiv_2309_07252.succ_leftExact`: Lemma `\label{succ_exact}` — exactness of the
    top row $0 \to C(S_\mu, \mathbb{Z}) \xrightarrow{\pi_\mu^*} C(S, \mathbb{Z}) \xrightarrow{g}
    C(S', \mathbb{Z})$ of Diagram `\eqref{comm_diagram}` (both injectivity of $\pi_\mu^*$ and
    exactness at $C(S, \mathbb{Z})$).
  - `Papers.arxiv_2309_07252.succDiffMap_eval_of_head`: Lemma `\label{Products.max_eq_eval}` —
    if $p \in P$ starts with $\mu$, then $g(\mathrm{ev}_S(p)) = \mathrm{ev}_{S'}(p^t)$.
  - `Papers.arxiv_2309_07252.tail_mem_goodProducts_succSubset`: if $p \in E(S)$ and $\mu \in p$,
    then $p^t \in E(S')$.
  - `Papers.arxiv_2309_07252.goodProducts_succ_disjoint_union`:
    Lemma `\label{GoodProducts.union_succ}` — $E(S)$ is the disjoint union of $E(S_\mu)$ and
    $E'(S) = \{p \in E(S) \mid \mu \in p\}$.
  - `Papers.arxiv_2309_07252.ordinalPredicate_succ`:
    successor induction step $Q(\mu) \to Q(\mu + 1)$.
- **Full induction and linear independence**:
  - `Papers.arxiv_2309_07252.ordinalPredicate_all`: $Q(\mu)$ holds for every ordinal $\mu$.
  - `Papers.arxiv_2309_07252.goodProducts_linearIndependent_closed`,
    `Papers.arxiv_2309_07252.goodProducts_linearIndependent_continuousMap_closed`: linear
    independence of $\mathrm{ev}_S(E(S))$ in $\mathrm{LocallyConstant}\; S\; \mathbb{Z}$ and
    $C(S, \mathbb{Z})$.

## Source correspondence

All references are to `nobeling.tex` (`arXiv:2309.07252`):
- Section 4.3 (`\label{subsec_indep}`, lines 465–691):
  - Base case (lines 475–480): `ordinalPredicate_zero`.
  - Limit case (lines 482–537, `\label{eval_image}`, `\label{Products.limitOrdinal}`,
    `\label{GoodProducts.union}`): `eval_image_lt_ord`, `goodProducts_limit_eq_iUnion`,
    `eval_goodProducts_limit_eq_iUnion`, `ordinalPredicate_limit`.
  - Successor case (lines 539–691, `\label{comm_diagram}`, Constructions 1–2,
    `\label{succ_exact}`, `\label{Products.max_eq_eval}`, unlabelled Lemma lines 629–659,
    `\label{GoodProducts.union_succ}`): `isClosed_succSubset`, `contained_succSubset`,
    `succDiffMap_apply`, `succ_leftExact`, `succDiffMap_eval_of_head`,
    `tail_mem_goodProducts_succSubset`, `goodProducts_succ_disjoint_union`,
    `ordinalPredicate_succ`.
  - Conclusion of induction (lines 473, 690): `ordinalPredicate_all`,
    `goodProducts_linearIndependent_closed`, `goodProducts_linearIndependent_continuousMap_closed`.
-/

@[expose] public section

open CategoryTheory Profinite.NobelingProof

namespace Papers.arxiv_2309_07252

universe u

variable {I : Type u} [LinearOrder I] [WellFoundedLT I]

section ZeroCase

/-- Base case $Q(0)$ of the transfinite induction: if every $x \in S$ has $x_i = \mathrm{false}$
for all $i \in I$, then $\mathrm{ev}_S : E(S) \to \mathrm{LocallyConstant}\; S\; \mathbb{Z}$ is
linearly independent. -/
theorem ordinalPredicate_zero : P I 0 :=
  GoodProducts.P0

end ZeroCase

section LimitCase

/-- For $\mu' < \mu$ and $p \in P$ whose entries all satisfy $\mathrm{ord}(i) < \mu'$, pulling
back $\mathrm{ev}_{S_{\mu'}}(\{q \in P \mid q < p\})$ along $\pi_{\mu'}^*$ yields
$\mathrm{ev}_{S_\mu}(\{q \in P \mid q < p\})$. -/
theorem eval_image_lt_ord (S : Set (I → Bool)) {μ' μ : Ordinal.{u}} (h : μ' < μ)
    {p : Products I} (hp : ∀ i ∈ p.val, ord I i < μ') :
    (πs' S h.le) '' (Products.eval (π S (ord I · < μ')) '' {q | q < p}) =
      Products.eval (π S (ord I · < μ)) '' {q | q < p} :=
  (Products.eval_πs_image' S h.le hp).symm

/-- For a limit ordinal $\mu$, $E(S_\mu) = \bigcup_{\mu' < \mu} E(S_{\mu'})$. -/
theorem goodProducts_limit_eq_iUnion (S : Set (I → Bool)) {μ : Ordinal.{u}}
    (hμ : Order.IsSuccLimit μ) :
    GoodProducts (π S (ord I · < μ)) =
      ⋃ (μ' : {o' : Ordinal.{u} // o' < μ}), GoodProducts (π S (ord I · < μ'.val)) := by
  ext p
  simp only [GoodProducts, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
  exact Products.limitOrdinal S hμ p |>.trans
    ⟨fun ⟨o', ho', hp⟩ ↦ ⟨o', ho', hp⟩, fun ⟨o', ho', hp⟩ ↦ ⟨o', ho', hp⟩⟩

/-- For a limit ordinal $\mu$ and a subset $S$ with $S = S_\mu$ (i.e. `contained S μ`),
$\mathrm{ev}_S(E(S)) = \bigcup_{\mu' < \mu} \pi_{\mu'}^*(\mathrm{ev}_{S_{\mu'}}(E(S_{\mu'})))$. -/
theorem eval_goodProducts_limit_eq_iUnion (S : Set (I → Bool)) {μ : Ordinal.{u}}
    (hμ : Order.IsSuccLimit μ) (hS : contained S μ) :
    GoodProducts.range S =
      ⋃ (μ' : {o' : Ordinal.{u} // o' < μ}), GoodProducts.smaller S μ'.val :=
  GoodProducts.union S hμ hS

/-- Limit step of the transfinite induction: if $\mu$ is a limit ordinal and $Q(\mu')$ holds
for all $\mu' < \mu$, then $Q(\mu)$ holds. -/
theorem ordinalPredicate_limit (μ : Ordinal.{u}) (hμ : Order.IsSuccLimit μ)
    (ih : ∀ μ' < μ, P I μ') : P I μ :=
  GoodProducts.Plimit μ hμ ih

end LimitCase

section SuccessorCase

variable (S : Set (I → Bool)) {μ : Ordinal.{u}}

/-- The auxiliary subset $S' = S_0 \cap \pi_\mu(S_1)$ is closed whenever $S$ is closed. -/
theorem isClosed_succSubset (hS : IsClosed S) (hμ : μ < Ordinal.type ((· < ·) : I → I → Prop)) :
    IsClosed (C' S hμ) :=
  isClosed_C' S hS hμ

/-- The auxiliary subset $S' = S_0 \cap \pi_\mu(S_1)$ satisfies the inductive containment
condition at $\mu$. -/
theorem contained_succSubset (hμ : μ < Ordinal.type ((· < ·) : I → I → Prop)) :
    contained (C' S hμ) μ :=
  contained_C' S hμ

/-- Pointwise evaluation of the difference linear map $g = g_1^* - g_0^* :
\mathrm{LocallyConstant}\; S\; \mathbb{Z} \to \mathrm{LocallyConstant}\; S'\; \mathbb{Z}$. -/
theorem succDiffMap_apply (hSμ : contained S (Order.succ μ))
    (hμ : μ < Ordinal.type ((· < ·) : I → I → Prop))
    (f : LocallyConstant S ℤ) (x : C' S hμ) :
    Linear_CC' S hSμ hμ f x = f (CC'₁ S hSμ hμ x) - f (CC'₀ S hμ x) :=
  rfl

/-- Exactness of the top row $0 \to C(S_\mu, \mathbb{Z}) \xrightarrow{\pi_\mu^*} C(S, \mathbb{Z})
\xrightarrow{g} C(S', \mathbb{Z})$ in the successor diagram: $\pi_\mu^*$ is a monomorphism
(injective) and the short complex is exact at $C(S, \mathbb{Z})$. -/
theorem succ_leftExact (hS : IsClosed S) (hSμ : contained S (Order.succ μ))
    (hμ : μ < Ordinal.type ((· < ·) : I → I → Prop)) :
    Mono (ModuleCat.ofHom (πs S μ)) ∧
      (ShortComplex.mk (ModuleCat.ofHom (πs S μ)) (ModuleCat.ofHom (Linear_CC' S hSμ hμ))
        (by ext : 2; apply CC_comp_zero)).Exact :=
  ⟨succ_mono S μ, succ_exact S hS hSμ hμ⟩

/-- If $p \in P$ starts with the element corresponding to $\mu$, then
$g(\mathrm{ev}_S(p)) = \mathrm{ev}_{S'}(p^t)$. -/
theorem succDiffMap_eval_of_head (hSμ : contained S (Order.succ μ))
    (hμ : μ < Ordinal.type ((· < ·) : I → I → Prop)) [Inhabited I]
    (p : Products I) (hp : p.val ≠ []) (hhead : p.val.head! = term I hμ) :
    Linear_CC' S hSμ hμ (p.eval S) = p.Tail.eval (C' S hμ) :=
  Products.max_eq_eval S hSμ hμ p hp hhead

/-- If $S$ is closed with $S = S_{\mu + 1}$, $p \in E(S)$, and $\mu \in p$, then its tail
$p^t$ lies in $E(S')$. -/
theorem tail_mem_goodProducts_succSubset (hS : IsClosed S) (hSμ : contained S (Order.succ μ))
    (hμ : μ < Ordinal.type ((· < ·) : I → I → Prop)) (p : GoodProducts.MaxProducts S hμ) :
    p.val.Tail ∈ GoodProducts (C' S hμ) :=
  GoodProducts.maxTail_isGood S hS hSμ hμ p
    (GoodProducts.span (π S (ord I · < μ)) (isClosed_proj S μ hS))

/-- $E(S)$ is the disjoint union of $E(S_\mu)$ and $E'(S) = \{p \in E(S) \mid \mu \in p\}$. -/
theorem goodProducts_succ_disjoint_union (hSμ : contained S (Order.succ μ))
    (hμ : μ < Ordinal.type ((· < ·) : I → I → Prop)) :
    GoodProducts S =
      GoodProducts (π S (ord I · < μ)) ∪ GoodProducts.MaxProducts S hμ ∧
    Disjoint (GoodProducts (π S (ord I · < μ))) (GoodProducts.MaxProducts S hμ) := by
  refine ⟨GoodProducts.union_succ S hSμ hμ, Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_⟩
  have hlt := Products.prop_of_isGood S (ord I · < μ) hp1 (term I hμ) hp2.2
  simp only [ord_term_aux, lt_self_iff_false] at hlt

/-- Successor step of the transfinite induction: $Q(\mu)$ implies $Q(\mu + 1)$. -/
theorem ordinalPredicate_succ (μ : Ordinal.{u}) (ih : P I μ) : P I (Order.succ μ) := by
  intro hμ S hS hSμ
  have hμ' : μ < Ordinal.type ((· < ·) : I → I → Prop) :=
    lt_of_lt_of_le (Order.lt_succ μ) hμ
  rw [GoodProducts.linearIndependent_iff_sum S hSμ hμ']
  refine ModuleCat.linearIndependent_leftExact (succ_exact S hS hSμ hμ') ?_ ?_
    (succ_mono S μ) (GoodProducts.square_commutes S hμ')
  · exact ih hμ'.le (π S (ord I · < μ)) (isClosed_proj S μ hS) (contained_proj S μ)
  · exact GoodProducts.linearIndependent_comp_of_eval S hS hSμ hμ'
      (GoodProducts.span (π S (ord I · < μ)) (isClosed_proj S μ hS))
      (ih hμ'.le (C' S hμ') (isClosed_C' S hS hμ') (contained_C' S hμ'))

end SuccessorCase

section LinearIndependenceConclusion

/-- The inductive predicate $Q(\mu)$ holds for every ordinal $\mu$. -/
theorem ordinalPredicate_all (μ : Ordinal.{u}) : P I μ :=
  GoodProducts.linearIndependentAux μ

/-- For any closed subset $S \subseteq \prod_{i \in I} \{0, 1\}$, the family
$\mathrm{ev}_S : E(S) \to \mathrm{LocallyConstant}\; S\; \mathbb{Z}$ is linearly independent. -/
theorem goodProducts_linearIndependent_closed (S : Set (I → Bool)) (hS : IsClosed S) :
    LinearIndependent ℤ (GoodProducts.eval S) :=
  GoodProducts.linearIndependent S hS

/-- For any closed subset $S \subseteq \prod_{i \in I} \{0, 1\}$, the family of good products
in $C(S, \mathbb{Z})$ is linearly independent over $\mathbb{Z}$. -/
theorem goodProducts_linearIndependent_continuousMap_closed (S : Set (I → Bool))
    (hS : IsClosed S) :
    LinearIndependent ℤ ((continuousMapIntLinearEquiv S).symm ∘ GoodProducts.eval S) :=
  (GoodProducts.linearIndependent S hS).map' (continuousMapIntLinearEquiv S).symm.toLinearMap
    (LinearEquiv.ker _)

end LinearIndependenceConclusion

end Papers.arxiv_2309_07252
