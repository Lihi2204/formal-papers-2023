module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, "The chain control set of discrete-time linear system on the affine two-dimensional
   Lie group", arXiv:2304.08705 (v1), https://arxiv.org/abs/2304.08705. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ControlSet
import Mathlib.Topology.Compactness.Compact

/-!
# General Properties of Discrete-Time Control Systems and Linear Systems on Lie Groups

This module provides the 1-to-1 paper-namespace recall of Section 2
(`\subsection{General properties}`) of Cavalheiro, Santana, and Cossich (`arXiv:2304.08705v1`),
building on the reusable foundations in `PaperLib/Optimization/Control/ControlSet.lean`. All
results are proved under standard Lean axioms.

## Main declarations

- `shiftSeq`, `compactSpace_controlSeq`, `continuous_shiftSeq`, `continuous_shiftSeq_uncurry`:
  bi-infinite control sequence space $\mathcal{U} = \prod_{i \in \mathbb{Z}} U$, compactness by
  Tychonoff's theorem, and continuity of the shift dynamical system $\Theta_k$.
- `biTrajectory`, `biTrajectory_cocycle`, `exists_biTrajectory_concat`: bi-infinite state
  trajectory $\varphi(k, x, u)$, the cocycle identity (Property 1), and positive/negative time
  concatenation (Property 2).
- `reachableSetIn`, `controllableSetIn`, `reachableSet`, `controllableSet` (Definition 1):
  finite-horizon and positive-time reachable and controllable sets $\mathcal{R}_k(x)$,
  $\mathcal{C}_k(x)$, $\mathcal{R}(x)$, and $\mathcal{C}(x)$.
- `IsForwardAccessible`, `IsBackwardAccessible`, `IsAccessible`: forward, backward, and joint
  accessibility via nonempty interior of reachable and controllable sets.
- `IsControlSet`, `isControlSet_eq_of_subset`, `isControlSet_eq_of_not_disjoint` (Definition 2):
  control sets and disjointness of distinct control sets.
- `IsControllableChain`, `IsChainControllable` (Definition 3):
  $(\varepsilon, k)$-controllable chains and chain controllability.
- `IsChainControlSet`, `isChainControlSet_eq_of_subset`, `isChainControlSet_eq_of_not_disjoint`
  (Definition 4): chain control sets and disjointness of distinct
  chain control sets.
- `IsGroupLinearControlSystem`, `groupLinear_symm_apply` (Definition 5):
  discrete-time linear control systems on groups $f_u(g) = f_u(e) f_0(g)$ and the inverse step
  formula.
- `prop52_biTrajectory_linear` (Proposition 6): cocycle factorization
  $\varphi(k, g, u) = \varphi(k, e, u) f_0^k(g)$.
-/

public section

namespace Papers.arxiv_2304_08705

/-! ### Bi-infinite control sequences, shift dynamics, and trajectories -/

/-- Left-shift $\Theta_k((u_j)_{j \in \mathbb{Z}}) = (u_{j+k})_{j \in \mathbb{Z}}$ on bi-infinite
control sequences `u : ℤ → U`. -/
abbrev shiftSeq {U : Type*} (k : ℤ) (u : ℤ → U) : ℤ → U :=
  Dynamics.shiftSeq k u

/-- Compactness of the bi-infinite control sequence space $\mathcal{U} = \prod_{i \in \mathbb{Z}} U$
when $U$ is compact (Tychonoff's theorem). -/
theorem compactSpace_controlSeq (U : Type*) [TopologicalSpace U] [CompactSpace U] :
    CompactSpace (ℤ → U) :=
  inferInstance

/-- Continuity of the fixed-time shift map $u \mapsto \Theta_k(u)$ on the product space
$\mathbb{Z} \to U$. -/
theorem continuous_shiftSeq {U : Type*} [TopologicalSpace U] (k : ℤ) :
    Continuous (shiftSeq k : (ℤ → U) → (ℤ → U)) :=
  continuous_pi fun j ↦ continuous_apply (j + k)

/-- Joint continuity of the shift dynamical system
$\Theta : \mathbb{Z} \times (\mathbb{Z} \to U) \to (\mathbb{Z} \to U)$, where $\mathbb{Z}$ carries
the discrete topology. -/
theorem continuous_shiftSeq_uncurry {U : Type*} [TopologicalSpace U] :
    Continuous (Function.uncurry (shiftSeq : ℤ → (ℤ → U) → (ℤ → U))) :=
  continuous_pi fun j ↦ continuous_prod_of_discrete_left.mpr fun k ↦ continuous_apply (j + k)

/-- Bi-infinite state trajectory $\varphi(k, x, u)$ on $\mathbb{Z}$ starting at $x \in X$ under
invertible step maps $f_u : X \simeq X$ and control sequence $u : \mathbb{Z} \to U$. -/
abbrev biTrajectory {X U : Type*} (f : U → X ≃ X) (x : X) (u : ℤ → U) : ℤ → X :=
  Dynamics.biTrajectory f x u

/-- Cocycle property of the bi-infinite trajectory:
$\varphi(t + s, g, u) = \varphi(t, \varphi(s, g, u), \Theta_s(u))$ for all $t, s \in \mathbb{Z}$. -/
theorem biTrajectory_cocycle {X U : Type*} (f : U → X ≃ X) (g : X) (u : ℤ → U) (t s : ℤ) :
    biTrajectory f g u (t + s) =
      biTrajectory f (biTrajectory f g u s) (shiftSeq s u) t :=
  Dynamics.biTrajectory_add f g u t s

/-- Trajectory concatenation for same-sign integer times: if $ts > 0$ in $\mathbb{Z}$, then for
any $u, v \in \mathcal{U}$ there exists $w \in \mathcal{U}$ satisfying
$\varphi(t, \varphi(s, g, u), v) = \varphi(t + s, g, w)$ for all $g \in X$. -/
theorem exists_biTrajectory_concat {X U : Type*} (f : U → X ≃ X) {t s : ℤ}
    (hts : 0 < t * s) (u v : ℤ → U) :
    ∃ w : ℤ → U, ∀ g : X,
      biTrajectory f (biTrajectory f g u s) v t = biTrajectory f g w (t + s) := by
  rcases mul_pos_iff.mp hts with ⟨ht, hs⟩ | ⟨ht, hs⟩
  · exact Dynamics.exists_biTrajectory_concat_pos f ht hs u v
  · exact Dynamics.exists_biTrajectory_concat_neg f ht hs u v

/-! ### Reachable sets, controllable sets, accessibility, and control sets -/

/-- The $k$-step forward reachable set $\mathcal{R}_k(x)$ from $x \in X$. -/
abbrev reachableSetIn {X U : Type*} (f : U → X ≃ X) (k : ℕ) (x : X) : Set X :=
  Dynamics.reachableSetIn f k x

/-- The $k$-step backward controllable set $\mathcal{C}_k(x)$ to $x \in X$. -/
abbrev controllableSetIn {X U : Type*} (f : U → X ≃ X) (k : ℕ) (x : X) : Set X :=
  Dynamics.controllableSetIn f k x

/-- The positive-time reachable set $\mathcal{R}(x) = \bigcup_{k \ge 1} \mathcal{R}_k(x)$ from
$x \in X$. -/
abbrev reachableSet {X U : Type*} (f : U → X ≃ X) (x : X) : Set X :=
  Dynamics.reachableSet f x

/-- The positive-time controllable set $\mathcal{C}(x) = \bigcup_{k \ge 1} \mathcal{C}_k(x)$ to
$x \in X$. -/
abbrev controllableSet {X U : Type*} (f : U → X ≃ X) (x : X) : Set X :=
  Dynamics.controllableSet f x

/-- Forward accessibility: $\mathrm{int}\,\mathcal{R}(x) \ne \emptyset$ for all $x \in X$. -/
abbrev IsForwardAccessible {X U : Type*} [TopologicalSpace X]
    (f : U → X ≃ X) : Prop :=
  Dynamics.IsForwardAccessible f

/-- Backward accessibility: $\mathrm{int}\,\mathcal{C}(x) \ne \emptyset$ for all
$x \in X$. -/
abbrev IsBackwardAccessible {X U : Type*} [TopologicalSpace X]
    (f : U → X ≃ X) : Prop :=
  Dynamics.IsBackwardAccessible f

/-- Accessibility of a discrete-time control system: both forward and backward accessibility hold
at every state. -/
abbrev IsAccessible {X U : Type*} [TopologicalSpace X]
    (f : U → X ≃ X) : Prop :=
  Dynamics.IsAccessible f

/-- A nonempty subset $D \subseteq X$ is a *control set* if it is forward controlled invariant,
satisfies $D \subseteq \overline{\mathcal{R}(x)}$ for all $x \in D$, and is maximal with these
properties. -/
abbrev IsControlSet {X U : Type*} [TopologicalSpace X]
    (f : U → X ≃ X) (D : Set X) : Prop :=
  Dynamics.IsControlSet f D

/-- Maximality of control sets: if $D_1 \subseteq D_2$ are control sets, then $D_1 = D_2$. -/
theorem isControlSet_eq_of_subset {X U : Type*} [TopologicalSpace X]
    {f : U → X ≃ X} {D₁ D₂ : Set X}
    (hD₁ : IsControlSet f D₁) (hD₂ : IsControlSet f D₂) (hsub : D₁ ⊆ D₂) :
    D₁ = D₂ :=
  hD₁.eq_of_subset hD₂ hsub

/-- Pairwise disjointness of distinct control sets under continuous step maps: if $D_1$ and $D_2$
are control sets with $D_1 \cap D_2 \ne \emptyset$, then $D_1 = D_2$. -/
theorem isControlSet_eq_of_not_disjoint {X U : Type*} [TopologicalSpace X]
    {f : U → X ≃ X} {D₁ D₂ : Set X}
    (hD₁ : IsControlSet f D₁) (hD₂ : IsControlSet f D₂)
    (hf : ∀ u : U, Continuous (f u)) (hnd : ¬ Disjoint D₁ D₂) :
    D₁ = D₂ :=
  hD₁.eq_of_not_disjoint hD₂ hf hnd

/-! ### Controllable chains and chain control sets -/

/-- Existence of an $(\varepsilon, k)$-controllable chain from $x$ to $y$ in $X$. -/
abbrev IsControllableChain {X U : Type*} [PseudoMetricSpace X]
    (f : U → X ≃ X) (ε : ℝ) (k : ℕ) (x y : X) : Prop :=
  Dynamics.IsControllableChain f ε k x y

/-- Chain controllability from $x$ to $y$: for every $\varepsilon > 0$ and $k \ge 1$, there is an
$(\varepsilon, k)$-controllable chain from $x$ to $y$. -/
abbrev IsChainControllable {X U : Type*} [PseudoMetricSpace X]
    (f : U → X ≃ X) (x y : X) : Prop :=
  Dynamics.IsChainControllable f x y

/-- A nonempty subset $E \subseteq X$ is a *chain control set* if it is bi-invariantly controlled,
every pair $x, y \in E$ is mutually chain controllable, and $E$ is maximal with these
properties. -/
abbrev IsChainControlSet {X U : Type*} [PseudoMetricSpace X]
    (f : U → X ≃ X) (E : Set X) : Prop :=
  Dynamics.IsChainControlSet f E

/-- Maximality of chain control sets: if $E_1 \subseteq E_2$ are chain control sets, then
$E_1 = E_2$. -/
theorem isChainControlSet_eq_of_subset {X U : Type*} [PseudoMetricSpace X]
    {f : U → X ≃ X} {E₁ E₂ : Set X}
    (hE₁ : IsChainControlSet f E₁) (hE₂ : IsChainControlSet f E₂) (hsub : E₁ ⊆ E₂) :
    E₁ = E₂ :=
  hE₁.eq_of_subset hE₂ hsub

/-- Pairwise disjointness of distinct chain control sets: if $E_1$ and $E_2$ are chain control
sets with $E_1 \cap E_2 \ne \emptyset$, then $E_1 = E_2$. -/
theorem isChainControlSet_eq_of_not_disjoint {X U : Type*} [PseudoMetricSpace X]
    {f : U → X ≃ X} {E₁ E₂ : Set X}
    (hE₁ : IsChainControlSet f E₁) (hE₂ : IsChainControlSet f E₂) (hnd : ¬ Disjoint E₁ E₂) :
    E₁ = E₂ :=
  hE₁.eq_of_not_disjoint hE₂ hnd

/-! ### Discrete-time linear control systems on groups -/

/-- A discrete-time control system on a group $G$ is *linear* if $f_0 : G \to G$ is a group
automorphism and $f_u(g) = f_u(e) \cdot f_0(g)$ for all $u \in U$ and $g \in G$. -/
abbrev IsGroupLinearControlSystem {G U : Type*} [Group G] [Zero U]
    (f : U → G ≃ G) : Prop :=
  Dynamics.IsGroupLinearControlSystem f

/-- Inverse step formula for a discrete-time linear control system on a group:
$(f_u)^{-1}(g) = f_0^{-1}((f_u(e))^{-1} \cdot g)$. -/
theorem groupLinear_symm_apply {G U : Type*} [Group G] [Zero U]
    {f : U → G ≃ G} (hf : IsGroupLinearControlSystem f) (u : U) (g : G) :
    (f u).symm g = hf.aut.symm ((f u 1)⁻¹ * g) :=
  hf.symm_apply u g

/-- Cocycle factorization of trajectories for a discrete-time linear control system on a group:
$\varphi(k, g, u) = \varphi(k, e, u) f_0^k(g)$ for all $g \in G$, $u \in \mathcal{U}$, and
$k \in \mathbb{Z}$. -/
theorem prop52_biTrajectory_linear {G U : Type*} [Group G] [Zero U]
    {f : U → G ≃ G} (hf : IsGroupLinearControlSystem f) (g : G) (u : ℤ → U) (k : ℤ) :
    biTrajectory f g u k = biTrajectory f 1 u k * (hf.aut ^ k) g :=
  hf.biTrajectory_eq_mul_zpow g u k

end Papers.arxiv_2304_08705
