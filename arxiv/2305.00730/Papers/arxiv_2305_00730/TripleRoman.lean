module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanath Kumar Vengaldas, Adarsh Reddy
   Muthyala, Bharath Chaitanya Konkati, P. Venkata Subba Reddy, "Integer Linear Programming
   Formulations for Triple and Quadruple Roman Domination Problems", arXiv:2305.00730 (v1),
   https://arxiv.org/abs/2305.00730v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00730.RomanVariants

/-!
# Section 2: Triple Roman Domination and ILP Formulations M3RDP-1, M3RDP-2, and M3RDP-3

Formalization of Section 2 (, , , ,
`ws-dmaa.tex:105–319`) of Vengaldas, Muthyala, Konkati, and Reddy (`arXiv:2305.00730v1`).

## Main declarations

- **Lemma 1 (`ws-dmaa.tex:234–249`)**:
  `Papers.arxiv_2305_00730.isTripleRomanDominatingFunction_replaceOneWithZero_of_adj_four`,
  `Papers.arxiv_2305_00730.no_adj_one_four_of_isMinTripleRomanDominatingFunction`.
- **Theorem 1 combinatorial core (`ws-dmaa.tex:250–274`)**:
  `Papers.arxiv_2305_00730.isTripleRomanDominatingFunction_shiftOneToNeighbor_of_two_twos`,
  `Papers.arxiv_2305_00730.isTripleRomanDominatingFunction_shiftOneToNeighbor_of_adj_three`,
  `Papers.arxiv_2305_00730.exists_oneCount_lt_isTripleRomanDominatingFunction_of_pos`,
  `Papers.arxiv_2305_00730.exists_no_one_isTripleRomanDominatingFunction_le`,
  `Papers.arxiv_2305_00730.exists_no_one_isMinTripleRomanDominatingFunction`,
  `Papers.arxiv_2305_00730.tripleRomanDominationNumber_eq_sInf_no_one`.
- **ILP formulations M3RDP-1, M3RDP-2, M3RDP-3 and Theorems 1–2 (`ws-dmaa.tex:107–318`)**:
  `Papers.arxiv_2305_00730.M3RDP1Vars`, `Papers.arxiv_2305_00730.M3RDP2Vars`,
  `Papers.arxiv_2305_00730.IsM3RDP1Feasible`, `Papers.arxiv_2305_00730.IsM3RDP2Feasible`,
  `Papers.arxiv_2305_00730.IsM3RDP3Feasible`,
  `Papers.arxiv_2305_00730.isM3RDP1Feasible_iff_linear`,
  `Papers.arxiv_2305_00730.isM3RDP2Feasible_iff_linear`,
  `Papers.arxiv_2305_00730.isM3RDP3Feasible_iff_linear`,
  `Papers.arxiv_2305_00730.m3rdp1Opt_eq_tripleRomanDominationNumber`,
  `Papers.arxiv_2305_00730.m3rdp2Opt_eq_tripleRomanDominationNumber`,
  `Papers.arxiv_2305_00730.m3rdp1Opt_eq_m3rdp2Opt`,
  `Papers.arxiv_2305_00730.IsM3RDP2Feasible.isM3RDP3Feasible`,
  `Papers.arxiv_2305_00730.five_le_vertexWeight_and_le_nine_of_two_le_sum`,
  `Papers.arxiv_2305_00730.isM3RDP2Feasible_projectToS2`,
  `Papers.arxiv_2305_00730.objective_projectToS2_le`,
  `Papers.arxiv_2305_00730.objective_projectToS2_lt_of_exists_two_le_sum`,
  `Papers.arxiv_2305_00730.isM3RDP2Feasible_of_isM3RDP3Feasible_eq_opt`,
  `Papers.arxiv_2305_00730.m3rdp2Opt_eq_m3rdp3Opt`,
  `Papers.arxiv_2305_00730.m3rdp3Opt_eq_tripleRomanDominationNumber`,
  `Papers.arxiv_2305_00730.tripleRomanDominationNumber_top_fin_three`.

## Source correspondence

-  (`ws-dmaa.tex:107–202`): M3RDP-1 variables, objective, and feasibility.
-  (`ws-dmaa.tex:204–274`): M3RDP-2, Lemma 1, and Theorem 1.
-  (`ws-dmaa.tex:276–318`): M3RDP-3 and Theorem 2 ($S_2 \subseteq S_3$, $H(v)$
  bounds, projection from $S_{32}$ to $S_2$, and $\gamma_{3R}'(G) = \gamma_{3R}''(G)$).

## Formalization Notes

See `Papers/arxiv_2305_00730/LiteralILPErrata.lean` and `README.md#formalization-notes` for
the literal rational constraints (1b)/(2b)/(3b) and reversed sign in (3c), together with
compiling counterexamples on connected graphs ($K_3$ and the Hajós graph $S_3$).
-/

@[expose] public section

namespace Papers.arxiv_2305_00730

open SimpleGraph

/-! ### 1. Label-`1` Elimination for Triple Roman Dominating Functions -/

section EliminateOne

variable {V : Type*} [Fintype V]

/-- If $h$ is a 3RDF of $G$ and $s, t$ are adjacent with $h(s) = 1$ and $h(t) = 4$, then
replacing $h(s)$ by $0$ yields a 3RDF of $G$. -/
theorem isTripleRomanDominatingFunction_replaceOneWithZero_of_adj_four {G : SimpleGraph V}
    {h : V → ℕ} (hh : IsTripleRomanDominatingFunction G h) {s t : V} (hst : G.Adj s t)
    (hs : h s = 1) (ht : h t = 4) :
    IsTripleRomanDominatingFunction G (replaceOneWithZero h s) := by
  refine ⟨fun v ↦ ?_, fun v hv0 ↦ ?_, fun v hv1 ↦ ?_, fun v hv2 ↦ ?_⟩
  · by_cases hvs : v = s
    · subst hvs; simp
    · rw [replaceOneWithZero_of_ne h hvs]; exact hh.1 v
  · rw [neighborCountEq_replaceOneWithZero G hs v (by decide),
      neighborCountEq_replaceOneWithZero G hs v (by decide),
      neighborCountEq_replaceOneWithZero G hs v (by decide),
      neighborCountGe_replaceOneWithZero G hs v (by decide)]
    by_cases hvs : v = s
    · subst hvs; exact Or.inr (Or.inr ((one_le_neighborCountEq_iff G h v 4).mpr ⟨t, hst, ht⟩))
    · rw [replaceOneWithZero_of_ne h hvs] at hv0; exact hh.2.1 v hv0
  · rw [neighborCountEq_replaceOneWithZero G hs v (by decide),
      neighborCountGe_replaceOneWithZero G hs v (by decide)]
    by_cases hvs : v = s
    · subst hvs; simp at hv1
    · rw [replaceOneWithZero_of_ne h hvs] at hv1; exact hh.2.2.1 v hv1
  · rw [neighborCountGe_replaceOneWithZero G hs v (by decide)]
    by_cases hvs : v = s
    · subst hvs; simp at hv2
    · rw [replaceOneWithZero_of_ne h hvs] at hv2; exact hh.2.2.2 v hv2

/-- No $\gamma_{3R}$-function of $G$ assigns labels $1$ and $4$ to adjacent vertices. -/
theorem no_adj_one_four_of_isMinTripleRomanDominatingFunction {G : SimpleGraph V} {h : V → ℕ}
    (hh : IsMinTripleRomanDominatingFunction G h) :
    ¬ ∃ v u : V, G.Adj v u ∧ h v = 1 ∧ h u = 4 := by
  rintro ⟨s, t, hst, hs, ht⟩
  have hle := tripleRomanDominationNumber_le_of_isTripleRomanDominatingFunction
    (isTripleRomanDominatingFunction_replaceOneWithZero_of_adj_four hh.1 hst hs ht)
  have hw := labelingWeight_replaceOneWithZero hs
  have hmin := hh.2
  omega

private lemma isTripleRomanDominatingFunction_shiftOneToNeighbor_of_zero_adj {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsTripleRomanDominatingFunction G f) {v u : V} (hv : f v = 1)
    (hu2 : 2 ≤ f u) (hu3 : f u ≤ 3) (hvu : G.Adj v u)
    (h0 : ∀ x, G.Adj x u → (x = v ∨ f x = 0) →
      3 ≤ neighborCountEq G (shiftOneToNeighbor f v u) x 2 ∨
      (1 ≤ neighborCountEq G (shiftOneToNeighbor f v u) x 3 ∧
        2 ≤ neighborCountGe G (shiftOneToNeighbor f v u) x 2) ∨
      1 ≤ neighborCountEq G (shiftOneToNeighbor f v u) x 4) :
    IsTripleRomanDominatingFunction G (shiftOneToNeighbor f v u) := by
  have huv : u ≠ v := by intro h; subst h; omega
  refine ⟨fun x ↦ ?_, fun x hx0 ↦ ?_, fun x hx1 ↦ ?_, fun x hx2 ↦ ?_⟩
  · by_cases hxv : x = v
    · subst hxv; simp
    · by_cases hxu : x = u
      · subst hxu; rw [shiftOneToNeighbor_second f huv]; omega
      · rw [shiftOneToNeighbor_other f hxv hxu]; exact hf.1 x
  · by_cases hxu : G.Adj x u
    · refine h0 x hxu ?_
      by_cases hxv : x = v
      · exact Or.inl hxv
      · have hxu_ne : x ≠ u := by
          intro h; subst h; rw [shiftOneToNeighbor_second f huv] at hx0; omega
        rw [shiftOneToNeighbor_other f hxv hxu_ne] at hx0; exact Or.inr hx0
    · have hxv : x ≠ v := fun h ↦ hxu (h ▸ hvu)
      have hxu_ne : x ≠ u := by
        intro h; subst h; rw [shiftOneToNeighbor_second f huv] at hx0; omega
      rw [shiftOneToNeighbor_other f hxv hxu_ne] at hx0
      rw [neighborCountEq_shiftOneToNeighbor_of_not_adj G hv hu2 hxu (by decide),
        neighborCountEq_shiftOneToNeighbor_of_not_adj G hv hu2 hxu (by decide),
        neighborCountEq_shiftOneToNeighbor_of_not_adj G hv hu2 hxu (by decide),
        neighborCountGe_shiftOneToNeighbor_of_not_adj G hv hu2 hxu (by decide)]
      exact hf.2.1 x hx0
  · have hxv : x ≠ v := by intro h; subst h; simp at hx1
    have hxu_ne : x ≠ u := by intro h; subst h; rw [shiftOneToNeighbor_second f huv] at hx1; omega
    rw [shiftOneToNeighbor_other f hxv hxu_ne] at hx1
    by_cases hxu : G.Adj x u
    · exact Or.inr (one_le_neighborCountGe_shiftOneToNeighbor_succ G hv hu2 hxu (by omega))
    · rw [neighborCountEq_shiftOneToNeighbor_of_not_adj G hv hu2 hxu (by decide),
        neighborCountGe_shiftOneToNeighbor_of_not_adj G hv hu2 hxu (by decide)]
      exact hf.2.2.1 x hx1
  · have hxv : x ≠ v := by intro h; subst h; simp at hx2
    have hxu_ne : x ≠ u := by intro h; subst h; rw [shiftOneToNeighbor_second f huv] at hx2; omega
    rw [shiftOneToNeighbor_other f hxv hxu_ne] at hx2
    exact (hf.2.2.2 x hx2).trans (neighborCountGe_le_shiftOneToNeighbor G hv hu2 x (by decide))

/-- Shifting label $1$ from a vertex $v$ with at least two label-$2$ neighbors to an adjacent
label-$2$ vertex $u$ preserves 3RDF validity. -/
theorem isTripleRomanDominatingFunction_shiftOneToNeighbor_of_two_twos {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsTripleRomanDominatingFunction G f) {v u : V} (hv : f v = 1)
    (hv2 : 2 ≤ neighborCountEq G f v 2) (hvu : G.Adj v u) (hu : f u = 2) :
    IsTripleRomanDominatingFunction G (shiftOneToNeighbor f v u) := by
  have hu2 : 2 ≤ f u := by omega
  refine isTripleRomanDominatingFunction_shiftOneToNeighbor_of_zero_adj hf hv hu2 (by omega) hvu
    fun x hxu hxv0 ↦ ?_
  have h13 : 1 ≤ neighborCountEq G (shiftOneToNeighbor f v u) x 3 := by
    simpa [hu] using one_le_neighborCountEq_shiftOneToNeighbor_succ G hv hu2 hxu
  rcases hxv0 with rfl | hx0
  · exact Or.inr (Or.inl ⟨h13,
      (hv2.trans (neighborCountEq_le_neighborCountGe G f x (by decide))).trans
        (neighborCountGe_le_shiftOneToNeighbor G hv hu2 x (by decide))⟩)
  · rcases hf.2.1 x hx0 with h3 | ⟨_, h2⟩ | h4
    · have h2 : 2 ≤ neighborCountEq G f x 2 := by omega
      exact Or.inr (Or.inl ⟨h13,
        (h2.trans (neighborCountEq_le_neighborCountGe G f x (by decide))).trans
          (neighborCountGe_le_shiftOneToNeighbor G hv hu2 x (by decide))⟩)
    · exact Or.inr (Or.inl ⟨h13,
        h2.trans (neighborCountGe_le_shiftOneToNeighbor G hv hu2 x (by decide))⟩)
    · rw [← neighborCountEq_shiftOneToNeighbor_of_ne G hv hu2 x (by decide)
        (by omega) (by omega)] at h4
      exact Or.inr (Or.inr h4)

/-- Shifting label $1$ from a vertex $v$ to an adjacent label-$3$ vertex $u$ preserves 3RDF
validity. -/
theorem isTripleRomanDominatingFunction_shiftOneToNeighbor_of_adj_three {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsTripleRomanDominatingFunction G f) {v u : V} (hv : f v = 1)
    (hvu : G.Adj v u) (hu : f u = 3) :
    IsTripleRomanDominatingFunction G (shiftOneToNeighbor f v u) := by
  have hu2 : 2 ≤ f u := by omega
  refine isTripleRomanDominatingFunction_shiftOneToNeighbor_of_zero_adj hf hv hu2 (by omega) hvu
    fun x hxu _ ↦ Or.inr (Or.inr ?_)
  simpa [hu] using one_le_neighborCountEq_shiftOneToNeighbor_succ G hv hu2 hxu

/-- Any 3RDF $f$ with at least one vertex of label $1$ admits a 3RDF $g$ of weight at most $w(f)$
with strictly fewer vertices of label $1$. -/
theorem exists_oneCount_lt_isTripleRomanDominatingFunction_of_pos {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsTripleRomanDominatingFunction G f) (hpos : 0 < oneCount f) :
    ∃ g : V → ℕ, IsTripleRomanDominatingFunction G g ∧
      labelingWeight g ≤ labelingWeight f ∧ oneCount g < oneCount f := by
  obtain ⟨v, hv⟩ := exists_eq_one_of_oneCount_pos hpos
  rcases hf.2.2.1 v hv with hv2 | hv3
  · obtain ⟨u, hvu, hu⟩ := (one_le_neighborCountEq_iff G f v 2).mp (by omega)
    have huv : u ≠ v := by intro h; subst h; omega
    have hc := oneCount_shiftOneToNeighbor (u := u) hv (by omega)
    exact ⟨shiftOneToNeighbor f v u,
      isTripleRomanDominatingFunction_shiftOneToNeighbor_of_two_twos hf hv hv2 hvu hu,
      le_of_eq (labelingWeight_shiftOneToNeighbor hv huv), by omega⟩
  · obtain ⟨u, hvu, hu3⟩ := (one_le_neighborCountGe_iff G f v 3).mp hv3
    have hu4 := hf.1 u
    have huv : u ≠ v := by intro h; subst h; omega
    rcases (by omega : f u = 3 ∨ f u = 4) with hu | hu
    · have hc := oneCount_shiftOneToNeighbor (u := u) hv (by omega)
      exact ⟨shiftOneToNeighbor f v u,
        isTripleRomanDominatingFunction_shiftOneToNeighbor_of_adj_three hf hv hvu hu,
        le_of_eq (labelingWeight_shiftOneToNeighbor hv huv), by omega⟩
    · have hw := labelingWeight_replaceOneWithZero hv
      have hc := oneCount_replaceOneWithZero hv
      exact ⟨replaceOneWithZero f v,
        isTripleRomanDominatingFunction_replaceOneWithZero_of_adj_four hf hvu hv hu,
        by omega, by omega⟩

/-- Every 3RDF $f$ of $G$ can be transformed into a 3RDF $g$ avoiding label $1$ with
$w(g) \le w(f)$. -/
theorem exists_no_one_isTripleRomanDominatingFunction_le {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsTripleRomanDominatingFunction G f) :
    ∃ g : V → ℕ, IsTripleRomanDominatingFunction G g ∧
      (∀ v, g v ≠ 1) ∧ labelingWeight g ≤ labelingWeight f := by
  suffices ∀ n : ℕ, ∀ f : V → ℕ, oneCount f = n → IsTripleRomanDominatingFunction G f →
      ∃ g : V → ℕ, IsTripleRomanDominatingFunction G g ∧
        (∀ v, g v ≠ 1) ∧ labelingWeight g ≤ labelingWeight f from this (oneCount f) f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hfn hf
    by_cases h0 : n = 0
    · subst h0; exact ⟨f, hf, (oneCount_eq_zero_iff f).mp hfn, le_rfl⟩
    · obtain ⟨f', hf', hwf', hcf'⟩ :=
        exists_oneCount_lt_isTripleRomanDominatingFunction_of_pos hf (by omega)
      obtain ⟨g, hg, hg1, hwg⟩ := ih (oneCount f') (hfn ▸ hcf') f' rfl hf'
      exact ⟨g, hg, hg1, hwg.trans hwf'⟩

/-- Every finite graph $G$ admits an optimal $\gamma_{3R}$-function avoiding label $1$. -/
theorem exists_no_one_isMinTripleRomanDominatingFunction (G : SimpleGraph V) :
    ∃ g : V → ℕ, IsMinTripleRomanDominatingFunction G g ∧ ∀ v, g v ≠ 1 := by
  obtain ⟨f, hf, hfw⟩ := exists_isTripleRomanDominatingFunction_eq_tripleRomanDominationNumber G
  obtain ⟨g, hg, hg1, hwg⟩ := exists_no_one_isTripleRomanDominatingFunction_le hf
  have hle := tripleRomanDominationNumber_le_of_isTripleRomanDominatingFunction hg
  exact ⟨g, ⟨hg, by omega⟩, hg1⟩

/-- $\gamma_{3R}(G)$ equals the minimum weight over all 3RDFs of $G$ avoiding label $1$. -/
theorem tripleRomanDominationNumber_eq_sInf_no_one (G : SimpleGraph V) :
    tripleRomanDominationNumber G = sInf {w : ℕ | ∃ f : V → ℕ,
      IsTripleRomanDominatingFunction G f ∧ (∀ v, f v ≠ 1) ∧ labelingWeight f = w} := by
  apply le_antisymm
  · refine le_csInf ⟨Fintype.card V * 3, fun _ ↦ 3, isTripleRomanDominatingFunction_const_three G,
      fun _ ↦ by norm_num, by simp⟩ fun w ⟨f, hf, _, hw⟩ ↦
      hw ▸ tripleRomanDominationNumber_le_of_isTripleRomanDominatingFunction hf
  · obtain ⟨g, ⟨hg, hgw⟩, hg1⟩ := exists_no_one_isMinTripleRomanDominatingFunction G
    exact Nat.sInf_le ⟨g, hg, hg1, hgw⟩

end EliminateOne

/-! ### 2. ILP Formulations M3RDP-1, M3RDP-2, and M3RDP-3 -/

/-- Decision variables $(p_v, q_v, r_v, s_v)_{v \in V}$ for M3RDP-1. -/
@[ext] structure M3RDP1Vars (V : Type*) where
  /-- Decision variable $p_v \in \{0, 1\}$ indicating $f(v) = 1$. -/ p : V → ℕ
  /-- Decision variable $q_v \in \{0, 1\}$ indicating $f(v) = 2$. -/ q : V → ℕ
  /-- Decision variable $r_v \in \{0, 1\}$ indicating $f(v) = 3$. -/ r : V → ℕ
  /-- Decision variable $s_v \in \{0, 1\}$ indicating $f(v) = 4$. -/ s : V → ℕ

namespace M3RDP1Vars

variable {V : Type*}

/-- Vertex labeling $f(v) = p_v + 2q_v + 3r_v + 4s_v$ induced by M3RDP-1 decision variables. -/
def toLabeling (vars : M3RDP1Vars V) (v : V) : ℕ :=
  vars.p v + 2 * vars.q v + 3 * vars.r v + 4 * vars.s v

/-- Canonical M3RDP-1 indicator decision variables associated to a labeling $f$. -/
def ofLabeling (f : V → ℕ) : M3RDP1Vars V :=
  ⟨fun v ↦ if f v = 1 then 1 else 0, fun v ↦ if f v = 2 then 1 else 0,
   fun v ↦ if f v = 3 then 1 else 0, fun v ↦ if f v = 4 then 1 else 0⟩

lemma toLabeling_ofLabeling {f : V → ℕ} (hf : ∀ v, f v ≤ 4) : (ofLabeling f).toLabeling = f := by
  ext v; have := hf v; dsimp [toLabeling, ofLabeling]; split_ifs <;> omega

variable [Fintype V]

/-- Objective function $\sum_{v \in V} (p_v + 2q_v + 3r_v + 4s_v)$ of M3RDP-1. -/
def objective (vars : M3RDP1Vars V) : ℕ :=
  ∑ v : V, (vars.p v + 2 * vars.q v + 3 * vars.r v + 4 * vars.s v)

lemma objective_eq_labelingWeight (vars : M3RDP1Vars V) :
    vars.objective = labelingWeight vars.toLabeling := rfl

/-- Sum $\sum_{u \in N(v)} q_u$ of label-$2$ decision variables over $N(v)$. -/
noncomputable def qNeighborSum (G : SimpleGraph V) (vars : M3RDP1Vars V) (v : V) : ℕ := by
  classical exact ∑ u ∈ Finset.univ.filter (G.Adj v), vars.q u

lemma qNeighborSum_eq_sum_ite (G : SimpleGraph V) (vars : M3RDP1Vars V) (v : V)
    [DecidablePred (G.Adj v)] :
    vars.qNeighborSum G v = ∑ u : V, if G.Adj v u then vars.q u else 0 := by
  classical
  rw [qNeighborSum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases h : G.Adj v u <;> simp [h]

/-- Sum $\sum_{u \in N(v)} r_u$ of label-$3$ decision variables over $N(v)$. -/
noncomputable def rNeighborSum (G : SimpleGraph V) (vars : M3RDP1Vars V) (v : V) : ℕ := by
  classical exact ∑ u ∈ Finset.univ.filter (G.Adj v), vars.r u

lemma rNeighborSum_eq_sum_ite (G : SimpleGraph V) (vars : M3RDP1Vars V) (v : V)
    [DecidablePred (G.Adj v)] :
    vars.rNeighborSum G v = ∑ u : V, if G.Adj v u then vars.r u else 0 := by
  classical
  rw [rNeighborSum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases h : G.Adj v u <;> simp [h]

/-- Sum $\sum_{u \in N(v)} s_u$ of label-$4$ decision variables over $N(v)$. -/
noncomputable def sNeighborSum (G : SimpleGraph V) (vars : M3RDP1Vars V) (v : V) : ℕ := by
  classical exact ∑ u ∈ Finset.univ.filter (G.Adj v), vars.s u

lemma sNeighborSum_eq_sum_ite (G : SimpleGraph V) (vars : M3RDP1Vars V) (v : V)
    [DecidablePred (G.Adj v)] :
    vars.sNeighborSum G v = ∑ u : V, if G.Adj v u then vars.s u else 0 := by
  classical
  rw [sNeighborSum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases h : G.Adj v u <;> simp [h]

/-- Auxiliary indicator $t_v \in \{0, 1\}$ equal to $1$ iff $\sum_{u \in N(v)} q_u \ge 1$. -/
noncomputable def tVal (G : SimpleGraph V) (vars : M3RDP1Vars V) (v : V) : ℕ := by
  classical exact if 1 ≤ ∑ u ∈ Finset.univ.filter (G.Adj v), vars.q u then 1 else 0

lemma tVal_def (G : SimpleGraph V) (vars : M3RDP1Vars V) (v : V) :
    vars.tVal G v = if 1 ≤ vars.qNeighborSum G v then 1 else 0 := rfl

/-- Auxiliary indicator $x_v \in \{0, 1\}$ equal to $1$ iff $\sum_{u \in N(v)} r_u \ge 1$. -/
noncomputable def xVal (G : SimpleGraph V) (vars : M3RDP1Vars V) (v : V) : ℕ := by
  classical exact if 1 ≤ ∑ u ∈ Finset.univ.filter (G.Adj v), vars.r u then 1 else 0

lemma xVal_def (G : SimpleGraph V) (vars : M3RDP1Vars V) (v : V) :
    vars.xVal G v = if 1 ≤ vars.rNeighborSum G v then 1 else 0 := rfl

end M3RDP1Vars

/-- Decision variables $(q_v, r_v, s_v)_{v \in V}$ for M3RDP-2 and M3RDP-3. -/
@[ext] structure M3RDP2Vars (V : Type*) where
  /-- Decision variable $q_v \in \{0, 1\}$ indicating $f(v) = 2$. -/ q : V → ℕ
  /-- Decision variable $r_v \in \{0, 1\}$ indicating $f(v) = 3$. -/ r : V → ℕ
  /-- Decision variable $s_v \in \{0, 1\}$ indicating $f(v) = 4$. -/ s : V → ℕ

namespace M3RDP2Vars

variable {V : Type*}

/-- Embed 3-variable decision variables $(q_v, r_v, s_v)$ into M3RDP-1 by setting $p_v = 0$. -/
def toM3RDP1Vars (vars : M3RDP2Vars V) : M3RDP1Vars V := ⟨fun _ ↦ 0, vars.q, vars.r, vars.s⟩

@[simp] lemma toM3RDP1Vars_p (vars : M3RDP2Vars V) : vars.toM3RDP1Vars.p = fun _ ↦ 0 := rfl
@[simp] lemma toM3RDP1Vars_q (vars : M3RDP2Vars V) : vars.toM3RDP1Vars.q = vars.q := rfl
@[simp] lemma toM3RDP1Vars_r (vars : M3RDP2Vars V) : vars.toM3RDP1Vars.r = vars.r := rfl
@[simp] lemma toM3RDP1Vars_s (vars : M3RDP2Vars V) : vars.toM3RDP1Vars.s = vars.s := rfl

/-- Per-vertex weight $H(v) = 2q_v + 3r_v + 4s_v$ for M3RDP-2 and M3RDP-3. -/
def vertexWeight (vars : M3RDP2Vars V) (v : V) : ℕ := 2 * vars.q v + 3 * vars.r v + 4 * vars.s v

lemma vertexWeight_def (vars : M3RDP2Vars V) (v : V) :
    vars.vertexWeight v = 2 * vars.q v + 3 * vars.r v + 4 * vars.s v := rfl

/-- Vertex labeling $f(v) = 2q_v + 3r_v + 4s_v$ induced by M3RDP-2/M3RDP-3 decision variables. -/
def toLabeling (vars : M3RDP2Vars V) (v : V) : ℕ := 2 * vars.q v + 3 * vars.r v + 4 * vars.s v

lemma toLabeling_def (vars : M3RDP2Vars V) (v : V) :
    vars.toLabeling v = 2 * vars.q v + 3 * vars.r v + 4 * vars.s v := rfl

@[simp] lemma toM3RDP1Vars_toLabeling (vars : M3RDP2Vars V) :
    vars.toM3RDP1Vars.toLabeling = vars.toLabeling := by
  ext v; simp [M3RDP1Vars.toLabeling, toM3RDP1Vars, toLabeling]

/-- Canonical M3RDP-2 indicator decision variables associated to a label-$1$-free labeling $f$. -/
def ofLabeling (f : V → ℕ) : M3RDP2Vars V :=
  ⟨fun v ↦ if f v = 2 then 1 else 0, fun v ↦ if f v = 3 then 1 else 0,
   fun v ↦ if f v = 4 then 1 else 0⟩

lemma toLabeling_ofLabeling {f : V → ℕ} (hf4 : ∀ v, f v ≤ 4) (hf1 : ∀ v, f v ≠ 1) :
    (ofLabeling f).toLabeling = f := by
  ext v; have := hf4 v; have := hf1 v; dsimp [toLabeling, ofLabeling]; split_ifs <;> omega

/-- Projection from $S_3$ to $S_2$: replace any vertex with $q_v + r_v + s_v \ge 2$ by
$(0, 0, 1)$ (label $4$). -/
def projectToS2 (vars : M3RDP2Vars V) : M3RDP2Vars V :=
  ⟨fun v ↦ if 2 ≤ vars.q v + vars.r v + vars.s v then 0 else vars.q v,
   fun v ↦ if 2 ≤ vars.q v + vars.r v + vars.s v then 0 else vars.r v,
   fun v ↦ if 2 ≤ vars.q v + vars.r v + vars.s v then 1 else vars.s v⟩

variable [Fintype V]

/-- Objective function $\sum_{v \in V} (2q_v + 3r_v + 4s_v)$ of M3RDP-2 and M3RDP-3. -/
def objective (vars : M3RDP2Vars V) : ℕ := ∑ v : V, vars.vertexWeight v

lemma objective_def (vars : M3RDP2Vars V) :
    vars.objective = ∑ v : V, vars.vertexWeight v := rfl

lemma objective_eq_labelingWeight (vars : M3RDP2Vars V) :
    vars.objective = labelingWeight vars.toLabeling := rfl

@[simp] lemma toM3RDP1Vars_objective (vars : M3RDP2Vars V) :
    vars.toM3RDP1Vars.objective = vars.objective := by
  simp [M3RDP1Vars.objective, objective, vertexWeight, toM3RDP1Vars]

/-- Sum $\sum_{u \in N(v)} q_u$ of label-$2$ decision variables over $N(v)$. -/
noncomputable def qNeighborSum (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V) : ℕ :=
  vars.toM3RDP1Vars.qNeighborSum G v

lemma qNeighborSum_def (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V) :
    vars.qNeighborSum G v = vars.toM3RDP1Vars.qNeighborSum G v := rfl

lemma qNeighborSum_eq_sum_ite (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V)
    [DecidablePred (G.Adj v)] :
    vars.qNeighborSum G v = ∑ u : V, if G.Adj v u then vars.q u else 0 :=
  vars.toM3RDP1Vars.qNeighborSum_eq_sum_ite G v

/-- Sum $\sum_{u \in N(v)} r_u$ of label-$3$ decision variables over $N(v)$. -/
noncomputable def rNeighborSum (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V) : ℕ :=
  vars.toM3RDP1Vars.rNeighborSum G v

lemma rNeighborSum_def (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V) :
    vars.rNeighborSum G v = vars.toM3RDP1Vars.rNeighborSum G v := rfl

lemma rNeighborSum_eq_sum_ite (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V)
    [DecidablePred (G.Adj v)] :
    vars.rNeighborSum G v = ∑ u : V, if G.Adj v u then vars.r u else 0 :=
  vars.toM3RDP1Vars.rNeighborSum_eq_sum_ite G v

/-- Sum $\sum_{u \in N(v)} s_u$ of label-$4$ decision variables over $N(v)$. -/
noncomputable def sNeighborSum (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V) : ℕ :=
  vars.toM3RDP1Vars.sNeighborSum G v

lemma sNeighborSum_def (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V) :
    vars.sNeighborSum G v = vars.toM3RDP1Vars.sNeighborSum G v := rfl

lemma sNeighborSum_eq_sum_ite (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V)
    [DecidablePred (G.Adj v)] :
    vars.sNeighborSum G v = ∑ u : V, if G.Adj v u then vars.s u else 0 :=
  vars.toM3RDP1Vars.sNeighborSum_eq_sum_ite G v

/-- Auxiliary indicator $t_v \in \{0, 1\}$ for M3RDP-2 and M3RDP-3. -/
noncomputable def tVal (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V) : ℕ :=
  vars.toM3RDP1Vars.tVal G v

lemma tVal_def (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V) :
    vars.tVal G v = if 1 ≤ vars.qNeighborSum G v then 1 else 0 := rfl

/-- Auxiliary indicator $x_v \in \{0, 1\}$ for M3RDP-2 and M3RDP-3. -/
noncomputable def xVal (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V) : ℕ :=
  vars.toM3RDP1Vars.xVal G v

lemma xVal_def (G : SimpleGraph V) (vars : M3RDP2Vars V) (v : V) :
    vars.xVal G v = if 1 ≤ vars.rNeighborSum G v then 1 else 0 := rfl

end M3RDP2Vars

/-- Per-vertex weight bounds on $H(v) = 2q_v + 3r_v + 4s_v$ for binary variables:
$H(v) \in [5, 9]$ when $q_v + r_v + s_v \ge 2$ and $H(v) \in [2, 4]$ when
$q_v + r_v + s_v = 1$. -/
theorem five_le_vertexWeight_and_le_nine_of_two_le_sum {V : Type*} (vars : M3RDP2Vars V) (v : V)
    (hbin : vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1) :
    (2 ≤ vars.q v + vars.r v + vars.s v → 5 ≤ vars.vertexWeight v ∧ vars.vertexWeight v ≤ 9) ∧
    (vars.q v + vars.r v + vars.s v = 1 → 2 ≤ vars.vertexWeight v ∧ vars.vertexWeight v ≤ 4) := by
  dsimp [M3RDP2Vars.vertexWeight]; omega

section ILPModels

variable {V : Type*} [Fintype V]

/-- Integer-clause feasibility predicate for M3RDP-1. -/
def IsM3RDP1Feasible (G : SimpleGraph V) (vars : M3RDP1Vars V) : Prop :=
  (∀ v, 1 ≤ vars.p v + vars.q v + vars.r v + vars.s v ∨ 3 ≤ vars.qNeighborSum G v ∨
    (1 ≤ vars.rNeighborSum G v ∧
      2 ≤ vars.qNeighborSum G v + vars.rNeighborSum G v + vars.sNeighborSum G v) ∨
    1 ≤ vars.sNeighborSum G v) ∧
  (∀ v, 2 * vars.p v ≤
    vars.qNeighborSum G v + 2 * (vars.rNeighborSum G v + vars.sNeighborSum G v)) ∧
  (∀ v, vars.q v ≤ vars.qNeighborSum G v + vars.rNeighborSum G v + vars.sNeighborSum G v) ∧
  (∀ v, vars.p v + vars.q v + vars.r v + vars.s v ≤ 1) ∧
  (∀ v, vars.p v ≤ 1 ∧ vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1)

/-- Integer-clause feasibility predicate for M3RDP-2. -/
def IsM3RDP2Feasible (G : SimpleGraph V) (vars : M3RDP2Vars V) : Prop :=
  (∀ v, 1 ≤ vars.q v + vars.r v + vars.s v ∨ 3 ≤ vars.qNeighborSum G v ∨
    (1 ≤ vars.rNeighborSum G v ∧
      2 ≤ vars.qNeighborSum G v + vars.rNeighborSum G v + vars.sNeighborSum G v) ∨
    1 ≤ vars.sNeighborSum G v) ∧
  (∀ v, vars.q v ≤ vars.qNeighborSum G v + vars.rNeighborSum G v + vars.sNeighborSum G v) ∧
  (∀ v, vars.q v + vars.r v + vars.s v ≤ 1) ∧
  (∀ v, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1)

/-- Integer-clause feasibility predicate for M3RDP-3, omitting the mutual-exclusivity constraint
$q_v + r_v + s_v \le 1$ while retaining $\sum_{u \in N(v)} (q_u + r_u + s_u) \ge q_v$. -/
def IsM3RDP3Feasible (G : SimpleGraph V) (vars : M3RDP2Vars V) : Prop :=
  (∀ v, 1 ≤ vars.q v + vars.r v + vars.s v ∨ 3 ≤ vars.qNeighborSum G v ∨
    (1 ≤ vars.rNeighborSum G v ∧
      2 ≤ vars.qNeighborSum G v + vars.rNeighborSum G v + vars.sNeighborSum G v) ∨
    1 ≤ vars.sNeighborSum G v) ∧
  (∀ v, vars.q v ≤ vars.qNeighborSum G v + vars.rNeighborSum G v + vars.sNeighborSum G v) ∧
  (∀ v, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1)

/-- Pure linear integer inequality characterization of `IsM3RDP1Feasible`: the zero-label
disjunctive constraint is identically equivalent to the single linear inequality
$3(p_v + q_v + r_v + s_v) + \sum_{u \in N(v)} (q_u + 2 r_u + 3 s_u) \ge 3$. -/
theorem isM3RDP1Feasible_iff_linear (G : SimpleGraph V) (vars : M3RDP1Vars V) :
    IsM3RDP1Feasible G vars ↔
      (∀ v, 3 ≤ 3 * (vars.p v + vars.q v + vars.r v + vars.s v) +
        (vars.qNeighborSum G v + 2 * vars.rNeighborSum G v + 3 * vars.sNeighborSum G v)) ∧
      (∀ v, 2 * vars.p v ≤
        vars.qNeighborSum G v + 2 * (vars.rNeighborSum G v + vars.sNeighborSum G v)) ∧
      (∀ v, vars.q v ≤ vars.qNeighborSum G v + vars.rNeighborSum G v + vars.sNeighborSum G v) ∧
      (∀ v, vars.p v + vars.q v + vars.r v + vars.s v ≤ 1) ∧
      (∀ v, vars.p v ≤ 1 ∧ vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1) := by
  refine and_congr_left' (forall_congr' fun v ↦ ⟨?_, ?_⟩)
  · rintro (h | h | ⟨h1, h2⟩ | h) <;> omega
  · intro h; omega

/-- Pure linear integer inequality characterization of `IsM3RDP2Feasible`. -/
theorem isM3RDP2Feasible_iff_linear (G : SimpleGraph V) (vars : M3RDP2Vars V) :
    IsM3RDP2Feasible G vars ↔
      (∀ v, 3 ≤ 3 * (vars.q v + vars.r v + vars.s v) +
        (vars.qNeighborSum G v + 2 * vars.rNeighborSum G v + 3 * vars.sNeighborSum G v)) ∧
      (∀ v, vars.q v ≤ vars.qNeighborSum G v + vars.rNeighborSum G v + vars.sNeighborSum G v) ∧
      (∀ v, vars.q v + vars.r v + vars.s v ≤ 1) ∧
      (∀ v, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1) := by
  refine and_congr_left' (forall_congr' fun v ↦ ⟨?_, ?_⟩)
  · rintro (h | h | ⟨h1, h2⟩ | h) <;> omega
  · intro h; omega

/-- Pure linear integer inequality characterization of `IsM3RDP3Feasible`. -/
theorem isM3RDP3Feasible_iff_linear (G : SimpleGraph V) (vars : M3RDP2Vars V) :
    IsM3RDP3Feasible G vars ↔
      (∀ v, 3 ≤ 3 * (vars.q v + vars.r v + vars.s v) +
        (vars.qNeighborSum G v + 2 * vars.rNeighborSum G v + 3 * vars.sNeighborSum G v)) ∧
      (∀ v, vars.q v ≤ vars.qNeighborSum G v + vars.rNeighborSum G v + vars.sNeighborSum G v) ∧
      (∀ v, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1) := by
  refine and_congr_left' (forall_congr' fun v ↦ ⟨?_, ?_⟩)
  · rintro (h | h | ⟨h1, h2⟩ | h) <;> omega
  · intro h; omega

/-- Optimal objective value of M3RDP-1 on $G$. -/
noncomputable def m3rdp1Opt (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ vars : M3RDP1Vars V, IsM3RDP1Feasible G vars ∧ vars.objective = w}

/-- Optimal objective value $\gamma_{3R}'(G)$ of M3RDP-2 on $G$. -/
noncomputable def m3rdp2Opt (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ vars : M3RDP2Vars V, IsM3RDP2Feasible G vars ∧ vars.objective = w}

/-- Optimal objective value $\gamma_{3R}''(G)$ of M3RDP-3 on $G$. -/
noncomputable def m3rdp3Opt (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ vars : M3RDP2Vars V, IsM3RDP3Feasible G vars ∧ vars.objective = w}

private lemma eq_zero_or_one_of_sum_le_one {p q r s : ℕ} (h : p + q + r + s ≤ 1) :
    (p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0) ∨ (p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 0) ∨
    (p = 0 ∧ q = 1 ∧ r = 0 ∧ s = 0) ∨ (p = 0 ∧ q = 0 ∧ r = 1 ∧ s = 0) ∨
    (p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 1) := by omega

omit [Fintype V] in
private lemma indicator_eq_boole {vars : M3RDP1Vars V} {u : V}
    (h : vars.p u + vars.q u + vars.r u + vars.s u ≤ 1) :
    vars.q u = (if vars.toLabeling u = 2 then 1 else 0) ∧
    vars.r u = (if vars.toLabeling u = 3 then 1 else 0) ∧
    vars.s u = (if vars.toLabeling u = 4 then 1 else 0) ∧
    vars.r u + vars.s u = (if 3 ≤ vars.toLabeling u then 1 else 0) ∧
    vars.q u + vars.r u + vars.s u = (if 2 ≤ vars.toLabeling u then 1 else 0) := by
  rcases eq_zero_or_one_of_sum_le_one h with
    ⟨hp, hq, hr, hs⟩ | ⟨hp, hq, hr, hs⟩ | ⟨hp, hq, hr, hs⟩ |
    ⟨hp, hq, hr, hs⟩ | ⟨hp, hq, hr, hs⟩ <;> simp [M3RDP1Vars.toLabeling, hp, hq, hr, hs]

private lemma sum_adj_eq_card_filter (G : SimpleGraph V) (v : V) (g : V → ℕ) (P : V → Prop)
    [DecidableRel G.Adj] [DecidablePred P] (h : ∀ u, g u = if P u then 1 else 0) :
    ∑ u ∈ Finset.univ.filter (G.Adj v), g u =
      (Finset.univ.filter fun u : V ↦ G.Adj v u ∧ P u).card := by
  rw [Finset.sum_congr rfl fun u _ ↦ h u, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]

private lemma neighborSums_eq_counts (G : SimpleGraph V) {vars : M3RDP1Vars V}
    (h1e : ∀ u, vars.p u + vars.q u + vars.r u + vars.s u ≤ 1) (v : V) :
    vars.qNeighborSum G v = neighborCountEq G vars.toLabeling v 2 ∧
    vars.rNeighborSum G v = neighborCountEq G vars.toLabeling v 3 ∧
    vars.sNeighborSum G v = neighborCountEq G vars.toLabeling v 4 ∧
    vars.rNeighborSum G v + vars.sNeighborSum G v = neighborCountGe G vars.toLabeling v 3 ∧
    vars.qNeighborSum G v + vars.rNeighborSum G v + vars.sNeighborSum G v =
      neighborCountGe G vars.toLabeling v 2 := by
  classical
  refine ⟨sum_adj_eq_card_filter G v _ _ fun u ↦ (indicator_eq_boole (h1e u)).1,
    sum_adj_eq_card_filter G v _ _ fun u ↦ (indicator_eq_boole (h1e u)).2.1,
    sum_adj_eq_card_filter G v _ _ fun u ↦ (indicator_eq_boole (h1e u)).2.2.1, ?_, ?_⟩
  · rw [M3RDP1Vars.rNeighborSum, M3RDP1Vars.sNeighborSum, ← Finset.sum_add_distrib]
    exact sum_adj_eq_card_filter G v _ _ fun u ↦ (indicator_eq_boole (h1e u)).2.2.2.1
  · rw [M3RDP1Vars.qNeighborSum, M3RDP1Vars.rNeighborSum, M3RDP1Vars.sNeighborSum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact sum_adj_eq_card_filter G v _ _ fun u ↦ (indicator_eq_boole (h1e u)).2.2.2.2

/-- An assignment `vars : M3RDP1Vars V` is feasible for M3RDP-1 if and only if
$p_v + q_v + r_v + s_v \le 1$ for all $v$ and `vars.toLabeling` is a 3RDF of $G$. -/
theorem isM3RDP1Feasible_iff_isTripleRomanDominatingFunction (G : SimpleGraph V)
    (vars : M3RDP1Vars V) : IsM3RDP1Feasible G vars ↔
      (∀ v, vars.p v + vars.q v + vars.r v + vars.s v ≤ 1) ∧
        IsTripleRomanDominatingFunction G vars.toLabeling := by
  refine ⟨fun ⟨h1b, h1c, h1d, h1e, _⟩ ↦ ⟨h1e, ?_⟩, fun ⟨h1e, hf⟩ ↦ ?_⟩
  · refine ⟨fun v ↦ by have := h1e v; dsimp [M3RDP1Vars.toLabeling]; omega,
      fun v hv0 ↦ ?_, fun v hv1 ↦ ?_, fun v hv2 ↦ ?_⟩
    · obtain ⟨hq, hr, hs, _, hqrs⟩ := neighborSums_eq_counts G h1e v; rw [← hq, ← hr, ← hs, ← hqrs]
      rcases h1b v with hpos | hrest
      · dsimp [M3RDP1Vars.toLabeling] at hv0; omega
      · exact hrest
    · obtain ⟨hq, _, _, hrs, _⟩ := neighborSums_eq_counts G h1e v; rw [← hq, ← hrs]
      have hp1 : vars.p v = 1 := by
        rcases eq_zero_or_one_of_sum_le_one (h1e v) with
          ⟨hp, hq, hr, hs⟩ | ⟨hp, hq, hr, hs⟩ | ⟨hp, hq, hr, hs⟩ |
          ⟨hp, hq, hr, hs⟩ | ⟨hp, hq, hr, hs⟩ <;> simp_all [M3RDP1Vars.toLabeling]
      have := h1c v; omega
    · obtain ⟨_, _, _, _, hqrs⟩ := neighborSums_eq_counts G h1e v; rw [← hqrs]
      have hq1 := (indicator_eq_boole (h1e v)).1
      simp only [hv2, ↓reduceIte] at hq1; have := h1d v; omega
  · refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, h1e, fun v ↦ by have := h1e v; omega⟩
    · obtain ⟨hq, hr, hs, _, hqrs⟩ := neighborSums_eq_counts G h1e v; rw [hqrs, hq, hr, hs]
      by_cases hv0 : vars.toLabeling v = 0
      · exact Or.inr (hf.2.1 v hv0)
      · left; dsimp [M3RDP1Vars.toLabeling] at hv0; omega
    · obtain ⟨hq, _, _, hrs, _⟩ := neighborSums_eq_counts G h1e v; rw [hq, hrs]
      by_cases hp1 : vars.p v = 1
      · have hv1 : vars.toLabeling v = 1 := by have := h1e v; dsimp [M3RDP1Vars.toLabeling]; omega
        rcases hf.2.2.1 v hv1 with h2 | h3 <;> omega
      · have := h1e v; omega
    · obtain ⟨_, _, _, _, hqrs⟩ := neighborSums_eq_counts G h1e v; rw [hqrs]
      by_cases hq1 : vars.q v = 1
      · have hv2 : vars.toLabeling v = 2 := by have := h1e v; dsimp [M3RDP1Vars.toLabeling]; omega
        have := hf.2.2.2 v hv2; omega
      · have := h1e v; omega

theorem isM3RDP1Feasible_ofLabeling {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsTripleRomanDominatingFunction G f) :
    IsM3RDP1Feasible G (M3RDP1Vars.ofLabeling f) := by
  rw [isM3RDP1Feasible_iff_isTripleRomanDominatingFunction]
  refine ⟨fun v ↦ by dsimp [M3RDP1Vars.ofLabeling]; split_ifs <;> omega, ?_⟩
  rwa [M3RDP1Vars.toLabeling_ofLabeling hf.1]

/-- Equivalence between `IsM3RDP2Feasible G vars` and `IsM3RDP1Feasible G vars.toM3RDP1Vars`. -/
theorem isM3RDP2Feasible_iff_isM3RDP1Feasible_toM3RDP1Vars (G : SimpleGraph V)
    (vars : M3RDP2Vars V) : IsM3RDP2Feasible G vars ↔ IsM3RDP1Feasible G vars.toM3RDP1Vars := by
  simp [IsM3RDP2Feasible, IsM3RDP1Feasible, M3RDP2Vars.toM3RDP1Vars,
    M3RDP2Vars.qNeighborSum, M3RDP2Vars.rNeighborSum, M3RDP2Vars.sNeighborSum]

/-- An assignment `vars : M3RDP2Vars V` is feasible for M3RDP-2 if and only if
$q_v + r_v + s_v \le 1$ for all $v$ and `vars.toLabeling` is a 3RDF of $G$ avoiding label $1$. -/
theorem isM3RDP2Feasible_iff_isTripleRomanDominatingFunction (G : SimpleGraph V)
    (vars : M3RDP2Vars V) : IsM3RDP2Feasible G vars ↔
      (∀ v, vars.q v + vars.r v + vars.s v ≤ 1) ∧
        IsTripleRomanDominatingFunction G vars.toLabeling ∧ ∀ v, vars.toLabeling v ≠ 1 := by
  rw [isM3RDP2Feasible_iff_isM3RDP1Feasible_toM3RDP1Vars,
    isM3RDP1Feasible_iff_isTripleRomanDominatingFunction, M3RDP2Vars.toM3RDP1Vars_toLabeling]
  refine ⟨fun ⟨h1e, hf⟩ ↦ ⟨fun v ↦ by simpa [M3RDP2Vars.toM3RDP1Vars] using h1e v, hf,
    fun v ↦ by dsimp [M3RDP2Vars.toLabeling]; omega⟩,
    fun ⟨h2d, hf, _⟩ ↦ ⟨fun v ↦ by simpa [M3RDP2Vars.toM3RDP1Vars] using h2d v, hf⟩⟩

theorem isM3RDP2Feasible_ofLabeling {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsTripleRomanDominatingFunction G f) (hf1 : ∀ v, f v ≠ 1) :
    IsM3RDP2Feasible G (M3RDP2Vars.ofLabeling f) := by
  rw [isM3RDP2Feasible_iff_isTripleRomanDominatingFunction]
  have hle := M3RDP2Vars.toLabeling_ofLabeling hf.1 hf1
  exact ⟨fun v ↦ by dsimp [M3RDP2Vars.ofLabeling]; split_ifs <;> omega,
    hle.symm ▸ hf, hle.symm ▸ hf1⟩

/-- The optimal objective value of M3RDP-1 equals $\gamma_{3R}(G)$. -/
theorem m3rdp1Opt_eq_tripleRomanDominationNumber (G : SimpleGraph V) :
    m3rdp1Opt G = tripleRomanDominationNumber G := by
  rw [m3rdp1Opt, tripleRomanDominationNumber_def]; congr 1; ext w; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨vars, hfeas, hw⟩ ↦ ?_, fun ⟨f, hf, hw⟩ ↦ ?_⟩
  · rw [isM3RDP1Feasible_iff_isTripleRomanDominatingFunction] at hfeas
    exact ⟨vars.toLabeling, hfeas.2, hw⟩
  · refine ⟨M3RDP1Vars.ofLabeling f, isM3RDP1Feasible_ofLabeling hf, ?_⟩
    rw [M3RDP1Vars.objective_eq_labelingWeight, M3RDP1Vars.toLabeling_ofLabeling hf.1, hw]

/-- The optimal objective value $\gamma_{3R}'(G)$ of M3RDP-2 equals $\gamma_{3R}(G)$. -/
theorem m3rdp2Opt_eq_tripleRomanDominationNumber (G : SimpleGraph V) :
    m3rdp2Opt G = tripleRomanDominationNumber G := by
  rw [m3rdp2Opt, tripleRomanDominationNumber_eq_sInf_no_one]
  congr 1; ext w; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨vars, hfeas, hw⟩ ↦ ?_, fun ⟨f, hf, hf1, hw⟩ ↦ ?_⟩
  · rw [isM3RDP2Feasible_iff_isTripleRomanDominatingFunction] at hfeas
    exact ⟨vars.toLabeling, hfeas.2.1, hfeas.2.2, hw⟩
  · refine ⟨M3RDP2Vars.ofLabeling f, isM3RDP2Feasible_ofLabeling hf hf1, ?_⟩
    rw [M3RDP2Vars.objective_eq_labelingWeight, M3RDP2Vars.toLabeling_ofLabeling hf.1 hf1, hw]

/-- M3RDP-1 and M3RDP-2 have identical optimal objective value
$\gamma_{3R}(G) = \gamma_{3R}'(G)$. -/
theorem m3rdp1Opt_eq_m3rdp2Opt (G : SimpleGraph V) : m3rdp1Opt G = m3rdp2Opt G := by
  rw [m3rdp1Opt_eq_tripleRomanDominationNumber, m3rdp2Opt_eq_tripleRomanDominationNumber]

/-! ### 3. Equivalence of M3RDP-2 and M3RDP-3 -/

/-- Inclusion $S_2 \subseteq S_3$: M3RDP-2 feasibility implies M3RDP-3 feasibility. -/
theorem IsM3RDP2Feasible.isM3RDP3Feasible {G : SimpleGraph V} {vars : M3RDP2Vars V}
    (h : IsM3RDP2Feasible G vars) : IsM3RDP3Feasible G vars := ⟨h.1, h.2.1, h.2.2.2⟩

private lemma one_le_sNeighborSum_projectToS2 {G : SimpleGraph V} {vars : M3RDP2Vars V}
    {v u : V} (hvu : G.Adj v u) (hu2 : 2 ≤ vars.q u + vars.r u + vars.s u) :
    1 ≤ vars.projectToS2.sNeighborSum G v := by
  classical
  have hu_mem : u ∈ Finset.univ.filter (G.Adj v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩
  have hsu : vars.projectToS2.toM3RDP1Vars.s u = 1 := by
    simp [M3RDP2Vars.toM3RDP1Vars, M3RDP2Vars.projectToS2, hu2]
  exact hsu ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu_mem

private lemma neighborSums_projectToS2_of_not_exists (G : SimpleGraph V) (vars : M3RDP2Vars V)
    {v : V} (hne : ¬ ∃ u, G.Adj v u ∧ 2 ≤ vars.q u + vars.r u + vars.s u) :
    vars.projectToS2.qNeighborSum G v = vars.qNeighborSum G v ∧
    vars.projectToS2.rNeighborSum G v = vars.rNeighborSum G v ∧
    vars.projectToS2.sNeighborSum G v = vars.sNeighborSum G v := by
  classical
  refine ⟨Finset.sum_congr rfl fun u hu ↦ ?_, Finset.sum_congr rfl fun u hu ↦ ?_,
    Finset.sum_congr rfl fun u hu ↦ ?_⟩ <;>
  · have hnu : ¬ (2 ≤ vars.q u + vars.r u + vars.s u) :=
      fun h2 ↦ hne ⟨u, (Finset.mem_filter.mp hu).2, h2⟩
    simp [M3RDP2Vars.toM3RDP1Vars, M3RDP2Vars.projectToS2, hnu]

/-- Projecting any M3RDP-3 feasible solution to $S_2$ produces an M3RDP-2 feasible solution. -/
theorem isM3RDP2Feasible_projectToS2 {G : SimpleGraph V} {vars : M3RDP2Vars V}
    (h : IsM3RDP3Feasible G vars) : IsM3RDP2Feasible G vars.projectToS2 := by
  rcases h with ⟨h3b, h3c, h3d⟩
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · by_cases hne : ∃ u, G.Adj v u ∧ 2 ≤ vars.q u + vars.r u + vars.s u
    · obtain ⟨u, hvu, hu2⟩ := hne
      exact Or.inr (Or.inr (Or.inr (one_le_sNeighborSum_projectToS2 hvu hu2)))
    · obtain ⟨hq_eq, hr_eq, hs_eq⟩ := neighborSums_projectToS2_of_not_exists G vars hne
      rw [hq_eq, hr_eq, hs_eq]
      rcases h3b v with hv1 | hrest
      · left; dsimp [M3RDP2Vars.projectToS2]; split_ifs <;> omega
      · exact Or.inr hrest
  · by_cases hne : ∃ u, G.Adj v u ∧ 2 ≤ vars.q u + vars.r u + vars.s u
    · obtain ⟨u, hvu, hu2⟩ := hne
      have hs1 := one_le_sNeighborSum_projectToS2 hvu hu2
      have hqv : vars.projectToS2.q v ≤ 1 := by
        have := h3d v; dsimp [M3RDP2Vars.projectToS2]; split_ifs <;> omega
      omega
    · obtain ⟨hq_eq, hr_eq, hs_eq⟩ := neighborSums_projectToS2_of_not_exists G vars hne
      rw [hq_eq, hr_eq, hs_eq]
      have hqv : vars.projectToS2.q v ≤ vars.q v := by
        dsimp [M3RDP2Vars.projectToS2]; split_ifs <;> omega
      exact hqv.trans (h3c v)
  · dsimp [M3RDP2Vars.projectToS2]; split_ifs <;> omega
  · have := h3d v; dsimp [M3RDP2Vars.projectToS2]; split_ifs <;> omega

/-- Projecting to $S_2$ never increases the M3RDP-2/M3RDP-3 objective value. -/
theorem objective_projectToS2_le (vars : M3RDP2Vars V) :
    vars.projectToS2.objective ≤ vars.objective := by
  refine Finset.sum_le_sum fun v _ ↦ ?_
  dsimp [M3RDP2Vars.vertexWeight, M3RDP2Vars.projectToS2]; split_ifs <;> omega

/-- If binary `vars` lies in $S_{32} = S_3 \setminus S_2$ ($\exists v, q_v + r_v + s_v \ge 2$),
projecting to $S_2$ strictly decreases the objective value. -/
theorem objective_projectToS2_lt_of_exists_two_le_sum (vars : M3RDP2Vars V)
    (hbin : ∀ v : V, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1)
    (hv : ∃ v : V, 2 ≤ vars.q v + vars.r v + vars.s v) :
    vars.projectToS2.objective < vars.objective := by
  obtain ⟨v₀, hv₀⟩ := hv
  refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩
  · dsimp [M3RDP2Vars.vertexWeight, M3RDP2Vars.projectToS2]; split_ifs <;> omega
  · have := hbin v₀
    simp only [M3RDP2Vars.vertexWeight, M3RDP2Vars.projectToS2, hv₀, ↓reduceIte]; omega

/-- M3RDP-2 and M3RDP-3 have identical optimal objective value
$\gamma_{3R}'(G) = \gamma_{3R}''(G)$. -/
theorem m3rdp2Opt_eq_m3rdp3Opt (G : SimpleGraph V) : m3rdp2Opt G = m3rdp3Opt G := by
  have hne2 : ({w : ℕ | ∃ vars : M3RDP2Vars V,
      IsM3RDP2Feasible G vars ∧ vars.objective = w}).Nonempty :=
    ⟨(M3RDP2Vars.ofLabeling (fun _ ↦ 3)).objective, M3RDP2Vars.ofLabeling (fun _ ↦ 3),
      isM3RDP2Feasible_ofLabeling (isTripleRomanDominatingFunction_const_three G)
        (fun _ ↦ by norm_num), rfl⟩
  have hne3 : ({w : ℕ | ∃ vars : M3RDP2Vars V,
      IsM3RDP3Feasible G vars ∧ vars.objective = w}).Nonempty := by
    obtain ⟨w, vars, h2, hw⟩ := hne2; exact ⟨w, vars, h2.isM3RDP3Feasible, hw⟩
  apply le_antisymm
  · refine le_csInf hne3 fun w ⟨vars, h3, hw⟩ ↦ hw ▸ ?_
    have hmem : vars.projectToS2.objective ∈
        {w : ℕ | ∃ vars' : M3RDP2Vars V, IsM3RDP2Feasible G vars' ∧ vars'.objective = w} :=
      ⟨vars.projectToS2, isM3RDP2Feasible_projectToS2 h3, rfl⟩
    exact (Nat.sInf_le hmem).trans (objective_projectToS2_le vars)
  · refine le_csInf hne2 fun w ⟨vars, h2, hw⟩ ↦ hw ▸ ?_
    have hmem : vars.objective ∈
        {w : ℕ | ∃ vars' : M3RDP2Vars V, IsM3RDP3Feasible G vars' ∧ vars'.objective = w} :=
      ⟨vars, h2.isM3RDP3Feasible, rfl⟩
    exact Nat.sInf_le hmem

/-- Every optimal solution of M3RDP-3 automatically lies in $S_2$ (satisfies
$q_v + r_v + s_v \le 1$ at every vertex). -/
theorem isM3RDP2Feasible_of_isM3RDP3Feasible_eq_opt {G : SimpleGraph V} {vars : M3RDP2Vars V}
    (h3 : IsM3RDP3Feasible G vars) (hopt : vars.objective = m3rdp3Opt G) :
    IsM3RDP2Feasible G vars := by
  refine ⟨h3.1, h3.2.1, fun v ↦ ?_, h3.2.2⟩
  by_contra hgt
  have hlt := objective_projectToS2_lt_of_exists_two_le_sum vars h3.2.2 ⟨v, by omega⟩
  have hle : m3rdp3Opt G ≤ vars.projectToS2.objective :=
    Nat.sInf_le ⟨vars.projectToS2, (isM3RDP2Feasible_projectToS2 h3).isM3RDP3Feasible, rfl⟩
  omega

/-- The optimal objective value $\gamma_{3R}''(G)$ of M3RDP-3 equals $\gamma_{3R}(G)$. -/
theorem m3rdp3Opt_eq_tripleRomanDominationNumber (G : SimpleGraph V) :
    m3rdp3Opt G = tripleRomanDominationNumber G := by
  rw [← m3rdp2Opt_eq_m3rdp3Opt, m3rdp2Opt_eq_tripleRomanDominationNumber]

private lemma neighborCountEq_top_fin_three_le_two (f : Fin 3 → ℕ) (v : Fin 3) (k : ℕ) :
    neighborCountEq (⊤ : SimpleGraph (Fin 3)) f v k ≤ 2 := by
  classical
  rw [neighborCountEq_def]
  refine le_trans (Finset.card_le_card (t := Finset.univ.erase v) ?_) (by simp)
  intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, top_adj] at hu
  exact Finset.mem_erase.mpr ⟨hu.1.symm, Finset.mem_univ u⟩

/-- The triple Roman domination number of the connected complete graph
$K_3 = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 3))$ is $4$. -/
theorem tripleRomanDominationNumber_top_fin_three :
    tripleRomanDominationNumber (⊤ : SimpleGraph (Fin 3)) = 4 := by
  apply le_antisymm
  · let f : Fin 3 → ℕ := ![4, 0, 0]
    have hf : IsTripleRomanDominatingFunction (⊤ : SimpleGraph (Fin 3)) f := by
      rw [isTripleRomanDominatingFunction_iff_exists_neighbors]
      refine ⟨by decide, fun v hv0 ↦ Or.inr (Or.inr ⟨0, ?_, rfl⟩), by decide, by decide⟩
      fin_cases v <;> simp [f] at hv0 ⊢
    exact (tripleRomanDominationNumber_le_of_isTripleRomanDominatingFunction hf).trans (by decide)
  · obtain ⟨f, hf, hfw⟩ :=
      exists_isTripleRomanDominatingFunction_eq_tripleRomanDominationNumber
        (⊤ : SimpleGraph (Fin 3))
    rw [← hfw, labelingWeight_def, Fin.sum_univ_three]
    have hf' := (isTripleRomanDominatingFunction_iff_exists_neighbors _ f).mp hf
    by_contra hlt
    have hsum : f 0 + f 1 + f 2 ≤ 3 := by omega
    have hno0 : ∀ v : Fin 3, f v ≠ 0 := by
      intro v hv0
      rcases hf'.2.1 v hv0 with h3 | ⟨u, w, hvu, hvw, huw, hfu, hfw'⟩ | ⟨z, _, hfz⟩
      · have := neighborCountEq_top_fin_three_le_two f v 2; omega
      · simp only [top_adj] at hvu hvw
        fin_cases v <;> fin_cases u <;> fin_cases w <;> simp_all
      · fin_cases z <;> simp_all <;> omega
    have h0 := hno0 0; have h1 := hno0 1; have h2 := hno0 2; have hf0 : f 0 = 1 := by omega
    rcases hf'.2.2.1 0 hf0 with ⟨u₁, _, _, _, _, hfu1, _⟩ | ⟨w, _, hfw'⟩
    · fin_cases u₁ <;> simp_all
    · fin_cases w <;> simp_all <;> omega

end ILPModels

end Papers.arxiv_2305_00730
