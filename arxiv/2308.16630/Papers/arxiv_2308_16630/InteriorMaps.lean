module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquin Diaz Boils, Orlando Galdames Bravo,
   "A lattice-ordered monoid on multilayer networks", arXiv:2308.16630,
   https://arxiv.org/abs/2308.16630. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import Mathlib.Order.Bounds.Defs

/-!
# Interior and Closure Mappings Determined by Tuples

This module formalizes Section 3 of Díaz-Boils and Galdames-Bravo,
*A lattice-ordered monoid on multilayer networks* (`arXiv:2308.16630`), bridging interior and
closure mappings on posets to `Order.IsIdempotentPosetComonad` and
`Order.IsIdempotentPosetMonad` from `PaperLib`.

## Main declarations

- `Papers.arxiv_2308_16630.lowerCone`, `Papers.arxiv_2308_16630.upperCone`: lower and upper
  cones $\mathcal{L}(A)$ and $\mathcal{U}(A)$ of a subset $A \subseteq P$.
- `Papers.arxiv_2308_16630.tupleReplace`: the tuple-replacement mapping $f_{\vec{a},\vec{b}}$
  replacing $a_i$ by $b_i$ and fixing all other elements of $P$.
- `Papers.arxiv_2308_16630.strictMono_pairReplace_iff`: characterization of strict monotonicity
  for single-pair replacement $f_{a,b}$ (Chajda–Länger Proposition 3.1).
- `Papers.arxiv_2308_16630.IsInteriorMap`, `Papers.arxiv_2308_16630.IsClosureMap`: the
  Galois-type definitions of interior and closure maps and their equivalences with
  `Order.IsIdempotentPosetComonad` and `Order.IsIdempotentPosetMonad`.
- `Papers.arxiv_2308_16630.isInteriorMap_tupleReplace_of_bot`,
  `Papers.arxiv_2308_16630.isClosureMap_tupleReplace_of_top`: lower-bounded and upper-bounded
  criteria for $f_{\vec{a},\vec{b}}$.
- `Papers.arxiv_2308_16630.isInteriorMap_tupleReplace_of_uniquePred`,
  `Papers.arxiv_2308_16630.isClosureMap_tupleReplace_of_uniqueSucc`: repaired covering criteria
  using unique greatest strict predecessors (resp. unique least strict successors).

## Source correspondence

- Section 3 (`interior`), Cones and $f_{\vec{a},\vec{b}}$: `lowerCone`, `upperCone`,
  `tupleReplace`, `strictMono_pairReplace_iff`.
- Section 3, Interior and closure equivalence: `IsInteriorMap`, `IsClosureMap`,
  `isInteriorMap_iff_isIdempotentPosetComonad`, `isClosureMap_iff_isIdempotentPosetMonad`.
- Section 3, Lower-bounded and upper-bounded propositions:
  `isInteriorMap_tupleReplace_of_bot`, `isClosureMap_tupleReplace_of_top`.
- Section 3, Covering propositions (repaired):
  `isInteriorMap_tupleReplace_of_uniquePred`, `isClosureMap_tupleReplace_of_uniqueSucc`.
-/

public section

namespace Papers.arxiv_2308_16630

section ConesAndReplace

variable {P : Type*}

/-- The lower cone $\mathcal{L}(A) = \{x \in P : \forall a \in A,\, x \le a\}$ of
$A \subseteq P$. -/
def lowerCone [Preorder P] (A : Set P) : Set P :=
  {x | ∀ a ∈ A, x ≤ a}

/-- Membership characterization of `lowerCone`. -/
@[simp, grind =]
theorem mem_lowerCone_iff [Preorder P] (A : Set P) (x : P) :
    x ∈ lowerCone A ↔ ∀ a ∈ A, x ≤ a := Iff.rfl

/-- The upper cone $\mathcal{U}(A) = \{x \in P : \forall a \in A,\, a \le x\}$ of
$A \subseteq P$. -/
def upperCone [Preorder P] (A : Set P) : Set P :=
  {x | ∀ a ∈ A, a ≤ x}

/-- Membership characterization of `upperCone`. -/
@[simp, grind =]
theorem mem_upperCone_iff [Preorder P] (A : Set P) (x : P) :
    x ∈ upperCone A ↔ ∀ a ∈ A, a ≤ x := Iff.rfl

/-- The mapping $f_{\vec{a},\vec{b}} : P \to P$ replacing the first matching `a i` with `b i`,
and leaving elements outside `Set.range a` unchanged. -/
noncomputable def tupleReplace {n : ℕ} (a b : Fin n → P) (x : P) : P := by
  classical
  exact match (List.finRange n).find? (fun i ↦ a i = x) with
  | some i => b i
  | none => x

/-- Outside `Set.range a`, `tupleReplace a b` acts as the identity. -/
theorem tupleReplace_eq_self_of_notMem {n : ℕ} (a b : Fin n → P) {x : P}
    (hx : x ∉ Set.range a) : tupleReplace a b x = x := by
  classical
  have hnone : (List.finRange n).find? (fun i ↦ a i = x) = none := by
    rw [List.find?_eq_none]
    intro i _
    simp only [decide_eq_true_eq]
    exact fun h ↦ hx ⟨i, h⟩
  simp [tupleReplace, hnone]

/-- When `a` and `b` are compatible (`a i = a j → b i = b j`), `tupleReplace a b (a i) = b i`. -/
theorem tupleReplace_apply_eq {n : ℕ} {a b : Fin n → P}
    (hwd : ∀ i j, a i = a j → b i = b j) (i : Fin n) :
    tupleReplace a b (a i) = b i := by
  classical
  cases h : (List.finRange n).find? (fun j ↦ a j = a i) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp) (h i (List.mem_finRange i))
  | some j =>
    have hj : a j = a i := by simpa using List.find?_some h
    simpa [tupleReplace, h] using hwd j i hj

/-- If `a` is injective, `tupleReplace a b (a i) = b i`. -/
theorem tupleReplace_apply_of_injective {n : ℕ} {a : Fin n → P} (b : Fin n → P)
    (ha : Function.Injective a) (i : Fin n) :
    tupleReplace a b (a i) = b i :=
  tupleReplace_apply_eq (fun _ _ h ↦ congrArg b (ha h)) i

/-- Every value `tupleReplace a b x` is either `x` or `b i` for some `i` with `x = a i`. -/
theorem tupleReplace_cases {n : ℕ} (a b : Fin n → P) (x : P) :
    (x ∉ Set.range a ∧ tupleReplace a b x = x) ∨
      ∃ i, x = a i ∧ tupleReplace a b x = b i := by
  classical
  cases h : (List.finRange n).find? (fun i ↦ a i = x) with
  | none =>
    left
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
    · exact absurd (decide_eq_true_eq.mpr hi)
        ((List.find?_eq_none.mp h) i (List.mem_finRange i))
    · dsimp only [tupleReplace]
      rw [h]
  | some i =>
    right
    have hi : a i = x := by simpa using List.find?_some h
    exact ⟨i, hi.symm, by simp [tupleReplace, h]⟩

/-- If `Set.range a` and `Set.range b` are disjoint, `tupleReplace a b` is idempotent. -/
theorem tupleReplace_idem_of_disjoint {n : ℕ} {a b : Fin n → P}
    (hdisj : Disjoint (Set.range a) (Set.range b)) (x : P) :
    tupleReplace a b (tupleReplace a b x) = tupleReplace a b x := by
  rcases tupleReplace_cases a b x with ⟨hnot, hfx⟩ | ⟨i, _, hfx⟩
  · rw [hfx]
    exact tupleReplace_eq_self_of_notMem a b hnot
  · rw [hfx]
    apply tupleReplace_eq_self_of_notMem
    intro hmem
    exact Set.disjoint_left.mp hdisj hmem ⟨i, rfl⟩

/-- Chajda–Länger Proposition 3.1 ($n = 1$): for $a \ne b$, the single-pair replacement
$f_{a,b}$ is strictly monotone if and only if $a$ and $b$ are incomparable and
$\mathcal{L}(\{a\}) \setminus \{a\} \subseteq \mathcal{L}(\{b\}) \setminus \{b\}$ and
$\mathcal{U}(\{a\}) \setminus \{a\} \subseteq \mathcal{U}(\{b\}) \setminus \{b\}$. -/
theorem strictMono_pairReplace_iff [PartialOrder P] {a b : P} (hab : a ≠ b) :
    StrictMono (tupleReplace (fun _ : Fin 1 ↦ a) (fun _ ↦ b)) ↔
      (¬ a ≤ b ∧ ¬ b ≤ a) ∧
        (lowerCone ({a} : Set P) \ {a} ⊆ lowerCone ({b} : Set P) \ {b}) ∧
        (upperCone ({a} : Set P) \ {a} ⊆ upperCone ({b} : Set P) \ {b}) := by
  have hf_a : tupleReplace (fun _ : Fin 1 ↦ a) (fun _ ↦ b) a = b :=
    tupleReplace_apply_eq (fun _ _ _ ↦ rfl) 0
  have hf_ne : ∀ {x : P}, x ≠ a → tupleReplace (fun _ : Fin 1 ↦ a) (fun _ ↦ b) x = x := by
    intro x hx
    apply tupleReplace_eq_self_of_notMem
    rintro ⟨_, rfl⟩
    exact hx rfl
  constructor
  · intro hsm
    have hnab : ¬ a ≤ b := by
      intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hab rfl
      · have hlt' := hsm hlt
        rw [hf_a, hf_ne hab.symm] at hlt'
        exact lt_irrefl b hlt'
    have hnba : ¬ b ≤ a := by
      intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hab rfl
      · have hlt' := hsm hlt
        rw [hf_ne hab.symm, hf_a] at hlt'
        exact lt_irrefl b hlt'
    refine ⟨⟨hnab, hnba⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hxa : x ≠ a := hx.2
      have hxle : x ≤ a := hx.1 a rfl
      have hxlt : x < a := lt_of_le_of_ne hxle hxa
      have hflt : x < b := by simpa [hf_a, hf_ne hxa] using hsm hxlt
      exact ⟨fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hflt.le, fun hxb ↦ by
        rw [Set.mem_singleton_iff.mp hxb] at hflt
        exact lt_irrefl b hflt⟩
    · have hxa : x ≠ a := hx.2
      have hax : a ≤ x := hx.1 a rfl
      have hlt : a < x := lt_of_le_of_ne hax hxa.symm
      have hflt : b < x := by simpa [hf_a, hf_ne hxa] using hsm hlt
      exact ⟨fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hflt.le, fun hxb ↦ by
        rw [Set.mem_singleton_iff.mp hxb] at hflt
        exact lt_irrefl b hflt⟩
  · rintro ⟨⟨_, _⟩, hL, hU⟩ x y hxy
    by_cases hxa : x = a
    · subst x
      have hy_ne : y ≠ a := hxy.ne'
      have hyU : y ∈ upperCone ({a} : Set P) \ {a} :=
        ⟨fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hxy.le, hy_ne⟩
      have hyB := hU hyU
      have hby : b ≤ y := hyB.1 b rfl
      have hby_ne : b ≠ y := fun h ↦ hyB.2 (Set.mem_singleton_iff.mpr h.symm)
      rw [hf_a, hf_ne hy_ne]
      exact lt_of_le_of_ne hby hby_ne
    · by_cases hya : y = a
      · subst y
        have hxL : x ∈ lowerCone ({a} : Set P) \ {a} :=
          ⟨fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hxy.le, hxa⟩
        have hxB := hL hxL
        have hxb : x ≤ b := hxB.1 b rfl
        have hxb_ne : x ≠ b := fun h ↦ hxB.2 (Set.mem_singleton_iff.mpr h)
        rw [hf_ne hxa, hf_a]
        exact lt_of_le_of_ne hxb hxb_ne
      · rw [hf_ne hxa, hf_ne hya]
        exact hxy

end ConesAndReplace

/-! ### Interior and closure mappings -/

section InteriorClosure

variable {P : Type*}

/-- A mapping `f : P → P` is *interior* if `f x ≤ y ↔ f x ≤ f y` for all `x, y : P`. -/
def IsInteriorMap [Preorder P] (f : P → P) : Prop :=
  ∀ x y : P, f x ≤ y ↔ f x ≤ f y

/-- Definitional characterization of `IsInteriorMap`. -/
theorem isInteriorMap_def [Preorder P] (f : P → P) :
    IsInteriorMap f ↔ ∀ x y : P, f x ≤ y ↔ f x ≤ f y := Iff.rfl

/-- Unfolding characterization of `IsInteriorMap`. -/
@[simp, grind =]
theorem isInteriorMap_iff [Preorder P] (f : P → P) :
    IsInteriorMap f ↔ ∀ x y : P, f x ≤ y ↔ f x ≤ f y := Iff.rfl

/-- A mapping `f : P → P` is *closure* if `x ≤ f y ↔ f x ≤ f y` for all `x, y : P`. -/
def IsClosureMap [Preorder P] (f : P → P) : Prop :=
  ∀ x y : P, x ≤ f y ↔ f x ≤ f y

/-- Definitional characterization of `IsClosureMap`. -/
theorem isClosureMap_def [Preorder P] (f : P → P) :
    IsClosureMap f ↔ ∀ x y : P, x ≤ f y ↔ f x ≤ f y := Iff.rfl

/-- Unfolding characterization of `IsClosureMap`. -/
@[simp, grind =]
theorem isClosureMap_iff [Preorder P] (f : P → P) :
    IsClosureMap f ↔ ∀ x y : P, x ≤ f y ↔ f x ≤ f y := Iff.rfl

/-- `IsInteriorMap f` is equivalent to `Order.IsIdempotentPosetComonad f` (monotone,
contractive $f(x) \le x$, and idempotent $f(f(x)) = f(x)$) on any partial order. -/
theorem isInteriorMap_iff_isIdempotentPosetComonad [PartialOrder P] (f : P → P) :
    IsInteriorMap f ↔ Order.IsIdempotentPosetComonad f := by
  constructor
  · intro hf
    have hle : ∀ x : P, f x ≤ x := fun x ↦ (hf x x).mpr le_rfl
    have hmono : Monotone f := fun x y hxy ↦ (hf x y).mp ((hle x).trans hxy)
    have hidem : ∀ x : P, f (f x) = f x :=
      fun x ↦ le_antisymm (hle (f x)) ((hf x (f x)).mp le_rfl)
    exact (Order.isIdempotentPosetComonad_iff f).mpr ⟨hmono, hle, hidem⟩
  · intro hf x y
    rw [Order.isIdempotentPosetComonad_iff] at hf
    rcases hf with ⟨hmono, hle, hidem⟩
    constructor
    · intro hxy
      simpa only [hidem x] using hmono hxy
    · intro hfxy
      exact hfxy.trans (hle y)

/-- `IsClosureMap f` is equivalent to `Order.IsIdempotentPosetMonad f` (monotone,
extensive $x \le f(x)$, and idempotent $f(f(x)) = f(x)$) on any partial order. -/
theorem isClosureMap_iff_isIdempotentPosetMonad [PartialOrder P] (f : P → P) :
    IsClosureMap f ↔ Order.IsIdempotentPosetMonad f := by
  constructor
  · intro hf
    have hle : ∀ x : P, x ≤ f x := fun x ↦ (hf x x).mpr le_rfl
    have hmono : Monotone f := fun x y hxy ↦ (hf x y).mp (hxy.trans (hle y))
    have hidem : ∀ x : P, f (f x) = f x :=
      fun x ↦ le_antisymm ((hf (f x) x).mp le_rfl) (hle (f x))
    exact (Order.isIdempotentPosetMonad_iff f).mpr ⟨hmono, hle, hidem⟩
  · intro hf x y
    rw [Order.isIdempotentPosetMonad_iff] at hf
    rcases hf with ⟨hmono, hle, hidem⟩
    constructor
    · intro hxy
      simpa only [hidem y] using hmono hxy
    · intro hfxy
      exact (hle x).trans hfxy

/-- Section 3 lower-bounded proposition: if $P$ has a bottom element $\bot$ and
$f_{\vec{a}, \vec{\bot}}$ is monotone, then $f_{\vec{a}, \vec{\bot}}$ is an interior mapping. -/
theorem isInteriorMap_tupleReplace_of_bot [PartialOrder P] [OrderBot P] {n : ℕ} (a : Fin n → P)
    (hmono : Monotone (tupleReplace a (fun _ ↦ (⊥ : P)))) :
    IsInteriorMap (tupleReplace a (fun _ ↦ (⊥ : P))) := by
  rw [isInteriorMap_iff_isIdempotentPosetComonad, Order.isIdempotentPosetComonad_iff]
  refine ⟨hmono, fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases tupleReplace_cases a (fun _ ↦ (⊥ : P)) x with ⟨_, hfx⟩ | ⟨_, _, hfx⟩
    · rw [hfx]
    · rw [hfx]; exact bot_le
  · rcases tupleReplace_cases a (fun _ ↦ (⊥ : P)) x with ⟨_, hfx⟩ | ⟨_, _, hfx⟩
    · rw [hfx, hfx]
    · rw [hfx]
      rcases tupleReplace_cases a (fun _ ↦ (⊥ : P)) (⊥ : P) with ⟨_, hbot⟩ | ⟨_, _, hbot⟩
      · exact hbot
      · exact hbot

/-- Section 3 upper-bounded proposition: if $P$ has a top element $\top$ and
$f_{\vec{a}, \vec{\top}}$ is monotone, then $f_{\vec{a}, \vec{\top}}$ is a closure mapping. -/
theorem isClosureMap_tupleReplace_of_top [PartialOrder P] [OrderTop P] {n : ℕ} (a : Fin n → P)
    (hmono : Monotone (tupleReplace a (fun _ ↦ (⊤ : P)))) :
    IsClosureMap (tupleReplace a (fun _ ↦ (⊤ : P))) := by
  rw [isClosureMap_iff_isIdempotentPosetMonad, Order.isIdempotentPosetMonad_iff]
  refine ⟨hmono, fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases tupleReplace_cases a (fun _ ↦ (⊤ : P)) x with ⟨_, hfx⟩ | ⟨_, _, hfx⟩
    · rw [hfx]
    · rw [hfx]; exact le_top
  · rcases tupleReplace_cases a (fun _ ↦ (⊤ : P)) x with ⟨_, hfx⟩ | ⟨_, _, hfx⟩
    · rw [hfx, hfx]
    · rw [hfx]
      rcases tupleReplace_cases a (fun _ ↦ (⊤ : P)) (⊤ : P) with ⟨_, htop⟩ | ⟨_, _, htop⟩
      · exact htop
      · exact htop

/-- Repaired Section 3 covering proposition for interior mappings: if $\{\vec{b}\} \cap
\{\vec{a}\} = \emptyset$, $a_i = a_j \implies b_i = b_j$, and each $b_i$ is the unique
greatest strict predecessor of $a_i$ ($b_i < a_i$ and $\forall z < a_i,\, z \le b_i$), then
$f_{\vec{a},\vec{b}}$ is an interior mapping. -/
theorem isInteriorMap_tupleReplace_of_uniquePred [PartialOrder P] {n : ℕ} {a b : Fin n → P}
    (hdisj : Disjoint (Set.range a) (Set.range b))
    (hpred : ∀ i, b i < a i ∧ ∀ z, z < a i → z ≤ b i) :
    IsInteriorMap (tupleReplace a b) := by
  rw [isInteriorMap_iff_isIdempotentPosetComonad, Order.isIdempotentPosetComonad_iff]
  refine ⟨?_, ?_, fun x ↦ tupleReplace_idem_of_disjoint hdisj x⟩
  · intro x y hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · rcases tupleReplace_cases a b x with ⟨_, hfx⟩ | ⟨i, hxi, hfx⟩
      · rcases tupleReplace_cases a b y with ⟨_, hfy⟩ | ⟨j, hyj, hfy⟩
        · rw [hfx, hfy]; exact hlt.le
        · rw [hfx, hfy]
          exact (hpred j).2 x (hyj ▸ hlt)
      · rcases tupleReplace_cases a b y with ⟨_, hfy⟩ | ⟨j, hyj, hfy⟩
        · rw [hfx, hfy]
          exact (hpred i).1.le.trans (hxi ▸ hlt.le)
        · rw [hfx, hfy]
          have hlt' : a i < a j := hxi ▸ hyj ▸ hlt
          exact (hpred i).1.le.trans ((hpred j).2 (a i) hlt')
  · intro x
    rcases tupleReplace_cases a b x with ⟨_, hfx⟩ | ⟨i, hxi, hfx⟩
    · rw [hfx]
    · rw [hfx, hxi]
      exact (hpred i).1.le

/-- Repaired Section 3 covering proposition for closure mappings (dual): if $\{\vec{b}\} \cap
\{\vec{a}\} = \emptyset$, and each $b_i$ is the unique least strict successor of $a_i$
($a_i < b_i$ and $\forall z,\, a_i < z \implies b_i \le z$), then $f_{\vec{a},\vec{b}}$ is a
closure mapping. -/
theorem isClosureMap_tupleReplace_of_uniqueSucc [PartialOrder P] {n : ℕ} {a b : Fin n → P}
    (hdisj : Disjoint (Set.range a) (Set.range b))
    (hsucc : ∀ i, a i < b i ∧ ∀ z, a i < z → b i ≤ z) :
    IsClosureMap (tupleReplace a b) := by
  rw [isClosureMap_iff_isIdempotentPosetMonad, Order.isIdempotentPosetMonad_iff]
  refine ⟨?_, ?_, fun x ↦ tupleReplace_idem_of_disjoint hdisj x⟩
  · intro x y hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · rcases tupleReplace_cases a b x with ⟨_, hfx⟩ | ⟨i, hxi, hfx⟩
      · rcases tupleReplace_cases a b y with ⟨_, hfy⟩ | ⟨j, hyj, hfy⟩
        · rw [hfx, hfy]; exact hlt.le
        · rw [hfx, hfy]
          exact (hyj ▸ hlt.le).trans (hsucc j).1.le
      · rcases tupleReplace_cases a b y with ⟨_, hfy⟩ | ⟨j, hyj, hfy⟩
        · rw [hfx, hfy]
          exact (hsucc i).2 y (hxi ▸ hlt)
        · rw [hfx, hfy]
          have hlt' : a i < a j := hxi ▸ hyj ▸ hlt
          exact ((hsucc i).2 (a j) hlt').trans (hsucc j).1.le
  · intro x
    rcases tupleReplace_cases a b x with ⟨_, hfx⟩ | ⟨i, hxi, hfx⟩
    · rw [hfx]
    · rw [hfx, hxi]
      exact (hsucc i).1.le

/-- Non-vacuous intended-domain witness for `isInteriorMap_tupleReplace_of_uniquePred` on the
4-element Boolean lattice `Bool × Bool` (replacing `(true, false)` by its unique strict
predecessor `(false, false)`). -/
theorem ex_unique_pred_interior_witness :
    IsInteriorMap (tupleReplace (fun _ : Fin 1 ↦ (true, false))
      (fun _ ↦ (false, false))) := by
  apply isInteriorMap_tupleReplace_of_uniquePred
  · rw [Set.disjoint_iff]
    rintro x ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
    cases h
  · intro _
    refine ⟨by simp [Prod.lt_iff], fun z hz ↦ ?_⟩
    have h1 := hz.le.1
    have h2 := hz.le.2
    have hne := hz.ne
    rcases z with ⟨z₁, z₂⟩
    cases z₁ <;> cases z₂
    · exact le_rfl
    · exact absurd h2 (by decide)
    · exact absurd rfl hne
    · exact absurd h2 (by decide)

end InteriorClosure

end Papers.arxiv_2308_16630
