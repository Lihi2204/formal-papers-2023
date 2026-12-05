module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, "Graph
   parameters, implicit representations and factorial properties", arXiv:2303.04453 (v1),
   https://arxiv.org/abs/2303.04453v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.HereditaryGraph.ChordalBipartiteSpeed
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Papers.arxiv_2303_04453.Defs

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Factorial Properties of Hypercube Subgraphs and $X$-Free Chordal Bipartite Graphs

This module formalizes Subsection 5.1 (*Induced subgraphs of hypercubes*) and the first half of
Subsection 5.2 (*Subclasses of chordal bipartite graphs*, up to Theorem `\label{thm:X}`) of Bogdan
Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, and Viktor Zamaraev, *Graph parameters,
implicit representations and factorial properties* (`arXiv:2303.04453v1`). Theorems `\label{thm:Y}`
and `\label{thm:Z}` and the proper-subgraph dichotomy for $2C_4$ and $2C_4^+$ are formalized in
`Papers.arxiv_2303_04453.ChordalBipartiteSubclasses`.

The proofs of `thm_hypercube_speed_le`, `hasAtMostFactorialSpeed_hypercubeSubgraphClass`,
`isFactorialGraphClass_hypercubeSubgraphClass`, `conj_hypercube_small_iff`, and
`thm_factorial_covering` rely exclusively on standard Lean axioms, while
`thm_forest_free_chordal_bipartite` and `thm_X` additionally use the allowlisted external pillar
`SimpleGraph.hasAtMostFactorialSpeed_forestFreeChordalBipartite`.

## Main declarations

- `Papers.arxiv_2303_04453.thm_hypercube_speed_le`,
  `Papers.arxiv_2303_04453.hasAtMostFactorialSpeed_hypercubeSubgraphClass`,
  `Papers.arxiv_2303_04453.isFactorialGraphClass_hypercubeSubgraphClass`,
  `Papers.arxiv_2303_04453.conj_hypercube_small_iff`: speed bounds and small-class conjecture
  for the hypercube induced-subgraph class $\mathcal{Q}$ (`main.tex` lines 1126–1188).
- `Papers.arxiv_2303_04453.thm_factorial_covering`,
  `Papers.arxiv_2303_04453.thm_forest_free_chordal_bipartite`: locally bounded covering
  criterion and forest-free chordal bipartite speed theorem (`main.tex` lines 1192–1195 &
  1271–1277).
- `Papers.arxiv_2303_04453.thm_X`: Theorem `\label{thm:X}`, factoriality of $X$-free chordal
  bipartite graphs (`main.tex` lines 1279–1306).
-/

public section

namespace Papers.arxiv_2303_04453

open SimpleGraph

/-! ### 1. Hypercube Induced Subgraphs ($\mathcal{Q}$) -/

section Hypercubes

private lemma exists_adj_dist_pred_of_reachable_ne {V : Type*} {G : SimpleGraph V} {r u : V}
    (hr : G.Reachable r u) (hne : u ≠ r) :
    ∃ p : V, G.Adj p u ∧ G.dist r p + 1 = G.dist r u := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hrev_len : w.reverse.length = G.dist r u := by simp [hw]
  rcases hrev : w.reverse with _ | @⟨_, p, _, hadj, rest⟩
  · exact absurd (Walk.eq_of_length_eq_zero (by simp [hrev] : w.reverse.length = 0)) hne
  · simp only [hrev, Walk.length_cons] at hrev_len
    obtain ⟨wp, hwp⟩ := rest.reverse.reachable.exists_walk_length_eq_dist
    have hle1 : G.dist r p ≤ rest.length := by simpa using G.dist_le rest.reverse
    have hle2 : G.dist r u ≤ G.dist r p + 1 :=
      (G.dist_le (wp.concat hadj.symm)).trans (by simp [hwp])
    exact ⟨p, hadj.symm, by omega⟩

/-- Every connected graph `H` on at most `n` vertices that embeds as an induced subgraph into
some hypercube $Q_m$ embeds into $Q_{n - 1}$ sending a chosen root `r` to the all-`false`
bitstring. -/
theorem exists_hypercubeGraph_embedding_of_connected {V : Type*} [Finite V] {H : SimpleGraph V}
    (hconn : H.Connected) (r : V) {m n : ℕ} (hcard : Nat.card V ≤ n)
    (f : H ↪g hypercubeGraph m) :
    ∃ φ : H ↪g hypercubeGraph (n - 1), φ r = fun _ ↦ false := by
  classical
  cases nonempty_fintype V
  have hbne : ∀ a b c : Bool, (bne a c = bne b c) ↔ a = b := by decide
  let f₀Fun : V → Fin m → Bool := fun u c ↦ bne (f u c) (f r c)
  let f₀ : H ↪g hypercubeGraph m :=
    { toFun := f₀Fun
      inj' := fun u v h ↦ f.injective <| funext fun c ↦ (hbne _ _ _).mp (congrFun h c)
      map_rel_iff' := fun {u v} ↦ by
        change (hypercubeGraph m).Adj (f₀Fun u) (f₀Fun v) ↔ H.Adj u v
        simp only [f₀Fun, hypercubeGraph_adj, ne_eq, hbne]
        exact f.map_rel_iff }
  have hf₀_root : ∀ c : Fin m, f₀ r c = false := fun c ↦ by
    change bne (f r c) (f r c) = false; cases f r c <;> rfl
  choose parent hparent_adj hparent_dist using fun (s : {u : V // u ≠ r}) ↦
    exists_adj_dist_pred_of_reachable_ne (hconn.preconnected r s.1) s.2
  choose flipCoord _ hflip_eq using fun (s : {u : V // u ≠ r}) ↦
    hypercubeGraph_adj.mp (f₀.map_rel_iff.mpr (hparent_adj s))
  let active : Finset (Fin m) := Finset.univ.image flipCoord
  have hactive_mem : ∀ (d : ℕ) (u : V), H.dist r u = d → ∀ c : Fin m,
      f₀ u c = true → c ∈ active := fun d ↦ by
    induction d with
    | zero =>
      intro u hd c htrue
      by_cases hur : u = r
      · subst hur; rw [hf₀_root c] at htrue; exact (Bool.false_ne_true htrue).elim
      · obtain ⟨_, _, hp⟩ := exists_adj_dist_pred_of_reachable_ne (hconn.preconnected r u) hur
        omega
    | succ d ih =>
      intro u hd c htrue
      have hur : u ≠ r := fun heq ↦ by subst heq; simp at hd
      by_cases hc : c = flipCoord ⟨u, hur⟩
      · exact hc ▸ Finset.mem_image_of_mem flipCoord (Finset.mem_univ _)
      · exact ih (parent ⟨u, hur⟩) (by have := hparent_dist ⟨u, hur⟩; rw [hd] at this; omega) c
          ((hflip_eq ⟨u, hur⟩ c hc).trans htrue)
  have hfalse_of_notMem : ∀ (u : V) {c : Fin m}, c ∉ active → f₀ u c = false := fun u {c} hc ↦ by
    cases h : f₀ u c; · rfl
    exact (hc (hactive_mem (H.dist r u) u rfl c h)).elim
  have hact_of_ne : ∀ {u v : V} {c : Fin m}, f₀ u c ≠ f₀ v c → c ∈ active := fun hne ↦ by
    by_contra hnot; exact hne (by rw [hfalse_of_notMem _ hnot, hfalse_of_notMem _ hnot])
  have hsub_card : Fintype.card {u : V // u ≠ r} = Fintype.card V - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase r) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  have hactive_card : Fintype.card active ≤ Fintype.card (Fin (n - 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    have h1 : active.card ≤ (Finset.univ : Finset {u : V // u ≠ r}).card := Finset.card_image_le
    rw [Finset.card_univ, hsub_card, ← Nat.card_eq_fintype_card] at h1; omega
  obtain ⟨ψ⟩ := Function.Embedding.nonempty_of_card_le hactive_card
  let φFun : V → Fin (n - 1) → Bool := fun u j ↦
    if h : ∃ a : active, ψ a = j then f₀ u h.choose.1 else false
  have hφ_apply : ∀ (u : V) (a : active), φFun u (ψ a) = f₀ u a.1 := fun u a ↦ by
    have hex : ∃ b : active, ψ b = ψ a := ⟨a, rfl⟩
    simp only [φFun, hex, ↓reduceDIte]; rw [ψ.injective hex.choose_spec]
  have hφ_of_not : ∀ (u : V) {j : Fin (n - 1)}, ¬ (∃ a : active, ψ a = j) → φFun u j = false :=
    fun u _ hnot ↦ dite_eq_right_iff.mpr fun h ↦ (hnot h).elim
  have hφ_inj : Function.Injective φFun := fun u v heq ↦ f₀.injective <| funext fun c ↦ by
    by_cases hc : c ∈ active
    · have := congrFun heq (ψ ⟨c, hc⟩); rwa [hφ_apply u ⟨c, hc⟩, hφ_apply v ⟨c, hc⟩] at this
    · rw [hfalse_of_notMem u hc, hfalse_of_notMem v hc]
  have hφ_adj : ∀ {u v : V}, (hypercubeGraph (n - 1)).Adj (φFun u) (φFun v) ↔ H.Adj u v := by
    intro u v
    rw [hypercubeGraph_adj_iff_existsUnique, ← f₀.map_rel_iff,
      hypercubeGraph_adj_iff_existsUnique]
    refine ⟨fun ⟨j, hj_ne, hj_uniq⟩ ↦ ?_, fun ⟨c, hc_ne, hc_uniq⟩ ↦ ?_⟩
    · by_cases hex : ∃ a : active, ψ a = j
      · obtain ⟨a, rfl⟩ := hex; rw [hφ_apply u a, hφ_apply v a] at hj_ne
        refine ⟨a.1, hj_ne, fun c hc_ne ↦ ?_⟩
        exact congrArg Subtype.val (ψ.injective (hj_uniq (ψ ⟨c, hact_of_ne hc_ne⟩)
          (by dsimp; rwa [hφ_apply u ⟨c, _⟩, hφ_apply v ⟨c, _⟩])))
      · exact False.elim (hj_ne (by rw [hφ_of_not u hex, hφ_of_not v hex]))
    · refine ⟨ψ ⟨c, hact_of_ne hc_ne⟩, by dsimp; rwa [hφ_apply u ⟨c, _⟩, hφ_apply v ⟨c, _⟩],
        fun j hj_ne ↦ ?_⟩
      dsimp at hj_ne; by_cases hex : ∃ a : active, ψ a = j
      · obtain ⟨a, rfl⟩ := hex; rw [hφ_apply u a, hφ_apply v a] at hj_ne
        exact congrArg ψ (Subtype.ext (hc_uniq a.1 hj_ne))
      · exact False.elim (hj_ne (by rw [hφ_of_not u hex, hφ_of_not v hex]))
  refine ⟨{ toFun := φFun, inj' := hφ_inj, map_rel_iff' := hφ_adj }, funext fun j ↦ ?_⟩
  change φFun r j = false
  by_cases hex : ∃ a : active, ψ a = j
  · obtain ⟨a, rfl⟩ := hex; rw [hφ_apply r a, hf₀_root]
  · exact hφ_of_not r hex

private def reconstructHypercubeEmb {n : ℕ} (p d : Fin n → Fin n) :
    ℕ → Fin n → Fin (n - 1) → Bool
  | 0, _ => fun _ ↦ false
  | k + 1, x => if p x = x then fun _ ↦ false else fun j ↦
      if j.val = (d x).val then !(reconstructHypercubeEmb p d k (p x) j)
      else reconstructHypercubeEmb p d k (p x) j

/-- **Speed bound for induced subgraphs of hypercubes**: for every `n : ℕ`, there are at most
$n^{2n}$ labeled $n$-vertex graphs in $\mathcal{Q}$. -/
theorem thm_hypercube_speed_le (n : ℕ) :
    classSpeed hypercubeSubgraphClass n ≤ n ^ (2 * n) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.mul_zero, Nat.pow_zero]
    exact (classSpeed_le_of_injective (fun _ ↦ ()) fun _ _ _ ↦
      Subtype.ext (SimpleGraph.ext (funext fun x ↦ x.elim0))).trans (by simp)
  · have hex_code : ∀ G : labeledGraphsInClass hypercubeSubgraphClass n,
        ∃ pd : (Fin n → Fin n) × (Fin n → Fin n), ∀ x y : Fin n, G.1.Adj x y ↔
          pd.1^[n] x = pd.1^[n] y ∧ (hypercubeGraph (n - 1)).Adj
            (reconstructHypercubeEmb pd.1 pd.2 n x) (reconstructHypercubeEmb pd.1 pd.2 n y) := by
      rintro ⟨G, hG⟩
      obtain ⟨m, ⟨f⟩⟩ := (hypercubeSubgraphClass_apply G).mp (mem_labeledGraphsInClass.mp hG)
      let r : G.ConnectedComponent → Fin n := fun C ↦ C.nonempty_supp.some
      have hr_comp : ∀ C : G.ConnectedComponent, G.connectedComponentMk (r C) = C :=
        fun C ↦ (C.mem_supp_iff (r C)).mp C.nonempty_supp.some_mem
      choose φ hφ_root using fun C : G.ConnectedComponent ↦
        exists_hypercubeGraph_embedding_of_connected C.connected_toSimpleGraph
          ⟨r C, C.nonempty_supp.some_mem⟩ (n := n)
          ((Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (by simp))
          (f.comp (Embedding.induce C.supp))
      let rootOf : Fin n → Fin n := fun x ↦ r (G.connectedComponentMk x)
      have hreach_root : ∀ x : Fin n, G.Reachable (rootOf x) x := fun x ↦
        ConnectedComponent.exact (hr_comp (G.connectedComponentMk x))
      choose par hpar_adj hpar_dist using fun (x : {x : Fin n // x ≠ rootOf x}) ↦
        exists_adj_dist_pred_of_reachable_ne (hreach_root x.1) x.2
      let p : Fin n → Fin n := fun x ↦ if hx : x = rootOf x then x else par ⟨x, hx⟩
      have hp_comp : ∀ x : Fin n, G.connectedComponentMk (p x) = G.connectedComponentMk x :=
        fun x ↦ by
          dsimp only [p]; split_ifs with hx
          exacts [rfl, ConnectedComponent.sound (hpar_adj ⟨x, hx⟩).reachable]
      have hp_root : ∀ x : Fin n, rootOf (p x) = rootOf x := fun x ↦ congrArg r (hp_comp x)
      let embOf : Fin n → Fin (n - 1) → Bool := fun x ↦
        φ (G.connectedComponentMk x) ⟨x, ((G.connectedComponentMk x).mem_supp_iff x).mpr rfl⟩
      have hemb_eq : ∀ {C : G.ConnectedComponent} {x : Fin n} (hx : x ∈ C.supp),
          embOf x = φ C ⟨x, hx⟩ := fun {C x} hx ↦ by
        have hc : G.connectedComponentMk x = C := (C.mem_supp_iff x).mp hx; subst hc; rfl
      have hemb_adj : ∀ {x : Fin n} (hx : x ≠ rootOf x),
          (hypercubeGraph (n - 1)).Adj (embOf (p x)) (embOf x) := fun {x} hx ↦ by
        have hadj : G.Adj (p x) x := by simp only [p, hx, ↓reduceDIte]; exact hpar_adj ⟨x, hx⟩
        rw [hemb_eq (((G.connectedComponentMk x).mem_supp_iff (p x)).mpr (hp_comp x)),
          hemb_eq (((G.connectedComponentMk x).mem_supp_iff x).mpr rfl)]
        exact (φ (G.connectedComponentMk x)).map_rel_iff.mpr hadj
      choose flipIdx hflip_ne hflip_eq using fun (x : {x : Fin n // x ≠ rootOf x}) ↦
        hypercubeGraph_adj.mp (hemb_adj x.2)
      let d : Fin n → Fin n := fun x ↦
        if hx : x = rootOf x then ⟨0, hn⟩ else Fin.castLE (by omega) (flipIdx ⟨x, hx⟩)
      have hiter_dist : ∀ (k : ℕ) (x : Fin n),
          G.dist (rootOf x) (p^[k] x) = G.dist (rootOf x) x - k ∧
            rootOf (p^[k] x) = rootOf x := fun k ↦ by
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x; rw [Function.iterate_succ_apply]
          obtain ⟨hd_ih, hr_ih⟩ := ih (p x); rw [hp_root x] at hd_ih hr_ih
          refine ⟨?_, hr_ih⟩
          by_cases hx : x = rootOf x
          · have hpx : p x = x := dite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim
            rw [hpx, Function.iterate_fixed hpx k, ← hx]; simp
          · have : G.dist (rootOf x) (p x) + 1 = G.dist (rootOf x) x := by
              simp only [p, hx, ↓reduceDIte]; exact hpar_dist ⟨x, hx⟩
            omega
      have hdist_lt_n : ∀ x : Fin n, G.dist (rootOf x) x < n := fun x ↦ by
        obtain ⟨w, hw_len⟩ := (hreach_root x).exists_walk_length_eq_dist
        have := Walk.length_bypass_le_length w; have := G.dist_le w.bypass
        have hsupp := (Walk.bypass_isPath w).support_nodup.length_le_card
        rw [Walk.length_support, Fintype.card_fin] at hsupp; omega
      have hp_iter_n : ∀ x : Fin n, p^[n] x = rootOf x := fun x ↦ by
        obtain ⟨hd0, hr0⟩ := hiter_dist n x; have hlt := hdist_lt_n x
        obtain ⟨w, hw⟩ := (hr0 ▸ hreach_root (p^[n] x)).exists_walk_length_eq_dist
        exact (Walk.eq_of_length_eq_zero (hw.trans (by omega))).symm
      have hemb_of_root : ∀ {x : Fin n}, x = rootOf x → embOf x = fun _ ↦ false := fun {x} hx ↦ by
        rw [hemb_eq (((G.connectedComponentMk x).mem_supp_iff x).mpr rfl)]
        exact (congrArg (φ _) (Subtype.ext hx)).trans (hφ_root _)
      have hrec_eq : ∀ (k : ℕ) (x : Fin n), G.dist (rootOf x) x ≤ k →
          reconstructHypercubeEmb p d k x = embOf x := fun k ↦ by
        induction k with
        | zero =>
          intro x hle; obtain ⟨w, hw⟩ := (hreach_root x).exists_walk_length_eq_dist
          simp [reconstructHypercubeEmb,
            hemb_of_root (Walk.eq_of_length_eq_zero (hw.trans (by omega))).symm]
        | succ k ih =>
          intro x hle
          by_cases hx : x = rootOf x
          · have hpx : p x = x := dite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim
            rw [reconstructHypercubeEmb, ite_eq_left_iff.mpr fun hnot ↦ (hnot hpx).elim,
              hemb_of_root hx]
          · have hpx_ne : p x ≠ x := by
              simp only [p, hx, ↓reduceDIte]; exact G.ne_of_adj (hpar_adj ⟨x, hx⟩)
            have hpd : G.dist (rootOf (p x)) (p x) ≤ k := by
              rw [hp_root x]
              have : G.dist (rootOf x) (p x) + 1 = G.dist (rootOf x) x := by
                simp only [p, hx, ↓reduceDIte]; exact hpar_dist ⟨x, hx⟩
              omega
            ext j
            simp only [reconstructHypercubeEmb, hpx_ne, ↓reduceIte, ih (p x) hpd,
              show (d x).val = (flipIdx ⟨x, hx⟩).val by simp [d, hx]]
            by_cases hj : j.val = (flipIdx ⟨x, hx⟩).val
            · have hjeq : j = flipIdx ⟨x, hx⟩ := Fin.ext hj; subst hjeq; simp only [↓reduceIte]
              exact (by decide : ∀ u v : Bool, u ≠ v → (!u) = v) _ _ (hflip_ne ⟨x, hx⟩)
            · simp only [hj, ↓reduceIte]
              exact hflip_eq ⟨x, hx⟩ j fun heq ↦ hj (congrArg Fin.val heq)
      refine ⟨(p, d), fun x y ↦ ?_⟩
      rw [hp_iter_n x, hp_iter_n y,
        hrec_eq n x (le_of_lt (hdist_lt_n x)), hrec_eq n y (le_of_lt (hdist_lt_n y))]
      refine ⟨fun hadj ↦ ?_, fun ⟨hreq, hadj_emb⟩ ↦ ?_⟩
      · have hcomp := ConnectedComponent.sound hadj.reachable
        rw [hemb_eq (((G.connectedComponentMk y).mem_supp_iff x).mpr hcomp),
          hemb_eq (((G.connectedComponentMk y).mem_supp_iff y).mpr rfl)]
        exact ⟨congrArg r hcomp, (φ (G.connectedComponentMk y)).map_rel_iff.mpr hadj⟩
      · have hcomp : G.connectedComponentMk x = G.connectedComponentMk y := by
          rw [← hr_comp (G.connectedComponentMk x), ← hr_comp (G.connectedComponentMk y)]
          exact congrArg G.connectedComponentMk hreq
        rw [hemb_eq (((G.connectedComponentMk y).mem_supp_iff x).mpr hcomp),
          hemb_eq (((G.connectedComponentMk y).mem_supp_iff y).mpr rfl)] at hadj_emb
        exact (φ (G.connectedComponentMk y)).map_rel_iff.mp hadj_emb
    choose enc henc using hex_code
    have henc_inj : Function.Injective enc := fun G₁ G₂ heq ↦
      Subtype.ext <| SimpleGraph.ext <| funext fun x ↦ funext fun y ↦
        propext ((henc G₁ x y).trans (by rw [heq, ← henc G₂ x y]))
    refine (classSpeed_le_of_injective enc henc_inj).trans ?_
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← Nat.pow_add, Nat.two_mul]; exact le_rfl

/-- The class $\mathcal{Q}$ of induced subgraphs of hypercubes has at most factorial speed. -/
theorem hasAtMostFactorialSpeed_hypercubeSubgraphClass :
    HasAtMostFactorialSpeed hypercubeSubgraphClass :=
  (hasAtMostFactorialSpeed_iff_exists_nat_pow_bound hypercubeSubgraphClass).mpr
    ⟨2, by omega, fun n _ ↦ (thm_hypercube_speed_le n).trans (Nat.pow_le_pow_left (by omega) _)⟩

private def matchingIdx {n : ℕ} (σ : Equiv.Perm (Fin (n / 2))) (x : Fin n) : ℕ :=
  if x.val < n / 2 then x.val
  else if hx₂ : x.val < 2 * (n / 2) then (σ.symm ⟨x.val - n / 2, by omega⟩).val
  else x.val

private def matchingVec {n : ℕ} (σ : Equiv.Perm (Fin (n / 2))) (x : Fin n) :
    Fin (2 * n) → Bool := fun c ↦
  decide (c.val = 2 * matchingIdx σ x) ||
    (decide (c.val = 2 * matchingIdx σ x + 1) && decide (¬ (n / 2 ≤ x.val ∧ x.val < 2 * (n / 2))))

/-- The class $\mathcal{Q}$ of induced subgraphs of hypercubes has at least factorial speed. -/
theorem hasAtLeastFactorialSpeed_hypercubeSubgraphClass :
    HasAtLeastFactorialSpeed hypercubeSubgraphClass := by
  classical
  have hfact : ∀ n : ℕ, (n / 2).factorial ≤ classSpeed hypercubeSubgraphClass n := fun n ↦ by
    have hidx_lt : ∀ σ (x : Fin n), matchingIdx σ x < n := fun σ x ↦ by
      dsimp only [matchingIdx]; split_ifs <;> omega
    have hvec_inj : ∀ σ : Equiv.Perm (Fin (n / 2)), Function.Injective (matchingVec σ) := by
      intro σ x y heq
      have hbx := hidx_lt σ x
      have hb_eq : matchingIdx σ x = matchingIdx σ y := by
        have h := congrFun heq ⟨2 * matchingIdx σ x, by omega⟩
        simp only [matchingVec, decide_true, Bool.true_or] at h
        rcases Bool.or_eq_true_iff.mp h.symm with h1 | h2
        · exact (of_decide_eq_true h1 |> fun he ↦ by omega)
        · exact False.elim (by have := of_decide_eq_true (Bool.and_elim_left h2); omega)
      have hp_eq : decide (¬ (n / 2 ≤ x.val ∧ x.val < 2 * (n / 2))) =
          decide (¬ (n / 2 ≤ y.val ∧ y.val < 2 * (n / 2))) := by
        have h := congrFun heq ⟨2 * matchingIdx σ x + 1, by omega⟩
        simpa [matchingVec, hb_eq,
          show ¬ (2 * matchingIdx σ y + 1 = 2 * matchingIdx σ y) by omega] using h
      by_cases hxm : n / 2 ≤ x.val ∧ x.val < 2 * (n / 2)
      · have hym : n / 2 ≤ y.val ∧ y.val < 2 * (n / 2) := by
          have := decide_eq_false_iff_not.mp (hp_eq.symm.trans (decide_eq_false (by omega))); tauto
        have hve : (σ.symm ⟨x.val - n / 2, by omega⟩).val =
            (σ.symm ⟨y.val - n / 2, by omega⟩).val := by
          simpa [matchingIdx, show ¬ x.val < n / 2 by omega, hxm.2,
            show ¬ y.val < n / 2 by omega, hym.2] using hb_eq
        have hsub := congrArg Fin.val (σ.symm.injective (Fin.ext hve))
        dsimp at hsub; exact Fin.ext (by omega)
      · have hynm : ¬ (n / 2 ≤ y.val ∧ y.val < 2 * (n / 2)) :=
          decide_eq_true_iff.mp (hp_eq.symm.trans (decide_eq_true hxm))
        have hxy : x.val = y.val := by
          by_cases hx₁ : x.val < n / 2 <;> by_cases hy₁ : y.val < n / 2
          · simpa [matchingIdx, hx₁, hy₁] using hb_eq
          · simpa [matchingIdx, hx₁, hy₁, show ¬ y.val < 2 * (n / 2) by omega] using hb_eq
          · simpa [matchingIdx, hx₁, show ¬ x.val < 2 * (n / 2) by omega, hy₁] using hb_eq
          · simpa [matchingIdx, hx₁, show ¬ x.val < 2 * (n / 2) by omega, hy₁,
              show ¬ y.val < 2 * (n / 2) by omega] using hb_eq
        exact Fin.ext hxy
    let mkGraph : Equiv.Perm (Fin (n / 2)) → labeledGraphsInClass hypercubeSubgraphClass n :=
      fun σ ↦ ⟨(hypercubeGraph (2 * n)).comap (matchingVec σ),
        mem_labeledGraphsInClass.mpr ((hypercubeSubgraphClass_apply _).mpr
          ⟨2 * n, ⟨⟨⟨matchingVec σ, hvec_inj σ⟩, Iff.rfl⟩⟩⟩)⟩
    have hmk_inj : Function.Injective mkGraph := fun σ₁ σ₂ heq ↦ by
      have hG := congrArg Subtype.val heq
      have hadj : ∀ (σ : Equiv.Perm (Fin (n / 2))) (i j : Fin (n / 2)),
          ((hypercubeGraph (2 * n)).comap (matchingVec σ)).Adj
            ⟨i.val, by omega⟩ ⟨n / 2 + j.val, by have := j.2; omega⟩ ↔ σ.symm j = i := by
        intro σ i j
        let u : Fin n := ⟨i.val, by omega⟩; let v : Fin n := ⟨n / 2 + j.val, by omega⟩
        change (hypercubeGraph (2 * n)).Adj (matchingVec σ u) (matchingVec σ v) ↔ σ.symm j = i
        have hiu : matchingIdx σ u = i.val := by simp [matchingIdx, u, i.2]
        have hjv : matchingIdx σ v = (σ.symm j).val := by
          simp only [matchingIdx, v, show ¬ n / 2 + j.val < n / 2 by omega,
            show n / 2 + j.val < 2 * (n / 2) by omega, ↓reduceDIte]
          exact congrArg (fun k : Fin (n / 2) ↦ (σ.symm k).val) (Fin.ext (by dsimp; omega))
        have hpu : ¬ (n / 2 ≤ u.val ∧ u.val < 2 * (n / 2)) := by dsimp [u]; omega
        have hpv : n / 2 ≤ v.val ∧ v.val < 2 * (n / 2) := by dsimp [v]; omega
        refine ⟨fun ⟨c, _, hc_eq⟩ ↦ ?_, fun heq_ij ↦ ?_⟩
        · by_contra hne
          have hval_ne : i.val ≠ (σ.symm j).val := fun h ↦ hne (Fin.ext h.symm)
          let c₀ : Fin (2 * n) := ⟨2 * i.val, by omega⟩
          let c₁ : Fin (2 * n) := ⟨2 * (σ.symm j).val, by omega⟩
          have hc₀ : matchingVec σ u c₀ ≠ matchingVec σ v c₀ := by
            simp [matchingVec, hiu, hjv, c₀, hval_ne,
              show ¬ 2 * i.val = 2 * (σ.symm j).val + 1 by omega]
          have hc₁ : matchingVec σ u c₁ ≠ matchingVec σ v c₁ := by
            simp [matchingVec, hiu, hjv, c₁, hval_ne.symm,
              show ¬ 2 * (σ.symm j).val = 2 * i.val + 1 by omega]
          have h0 : c₀ = c := by_contra fun h ↦ hc₀ (hc_eq c₀ h)
          have h1 : c₁ = c := by_contra fun h ↦ hc₁ (hc_eq c₁ h)
          have := congrArg Fin.val (h0.trans h1.symm); dsimp [c₀, c₁] at this; omega
        · have hjv' : matchingIdx σ v = i.val := by rw [hjv, heq_ij]
          refine ⟨⟨2 * i.val + 1, by omega⟩, by simp [matchingVec, hiu, hjv', hpu, hpv],
            fun c hc ↦ ?_⟩
          have : c.val ≠ 2 * i.val + 1 := fun h ↦ hc (Fin.ext h)
          simp [matchingVec, hiu, hjv', this]
      ext i
      have hiff : σ₁.symm (σ₁ i) = i ↔ σ₂.symm (σ₁ i) = i := by
        rw [← hadj σ₁ i (σ₁ i), ← hadj σ₂ i (σ₁ i)]
        exact iff_of_eq (congrArg (fun (G : SimpleGraph (Fin n)) ↦
          G.Adj ⟨i.val, by omega⟩ ⟨n / 2 + (σ₁ i).val, by have := (σ₁ i).2; omega⟩) hG)
      exact congrArg Fin.val ((σ₂.apply_symm_apply (σ₁ i)).symm.trans
        (congrArg σ₂ (hiff.mp (σ₁.symm_apply_apply i))))
    have : Finite (labeledGraphsInClass hypercubeSubgraphClass n) :=
      (finite_labeledGraphsInClass _ n).to_subtype
    rw [classSpeed_eq_natCard, show (n / 2).factorial = Nat.card (Equiv.Perm (Fin (n / 2))) by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]]
    exact Nat.card_le_card_of_injective mkGraph hmk_inj
  rw [hasAtLeastFactorialSpeed_iff]
  refine ⟨1 / 16, by norm_num, 36, fun n hn ↦ ?_⟩
  let m := n / 2; let k := m / 2
  have hpow : ∀ a b : ℕ, a ^ b * a.factorial ≤ (a + b).factorial := fun a b ↦ by
    induction b with
    | zero => simp
    | succ b ih =>
      calc a ^ (b + 1) * a.factorial = a * (a ^ b * a.factorial) := by rw [Nat.pow_succ']; ring
        _ ≤ a * (a + b).factorial := Nat.mul_le_mul_left a ih
        _ ≤ (a + b + 1) * (a + b).factorial := Nat.mul_le_mul_right _ (by omega)
        _ = (a + (b + 1)).factorial := by rw [← Nat.add_assoc, ← Nat.factorial_succ]
  have hk_le_speed : k ^ k ≤ classSpeed hypercubeSubgraphClass n :=
    ((Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)).trans <|
      (hpow k k).trans (Nat.factorial_le (by dsimp [k]; omega))).trans (hfact n)
  have hk9 : 9 ≤ k := by dsimp [k, m]; omega
  have hn_le_sq : n ≤ k ^ 2 := by
    have h1 : n < 4 * (k + 1) := by dsimp [k, m]; omega
    have h2 : 9 * k ≤ k * k := Nat.mul_le_mul_right k hk9
    rw [sq]; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by dsimp [k, m]; omega : 0 < k)
  have hlog_n_le : Real.log (n : ℝ) ≤ 2 * Real.log (k : ℝ) := by
    have h := Real.log_le_log (by positivity)
      (show (n : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) by exact_mod_cast hn_le_sq)
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_two] at h
  have hk_real : (n : ℝ) / 8 ≤ (k : ℝ) := by
    have : (n : ℝ) ≤ 8 * (k : ℝ) := by exact_mod_cast (by dsimp [k, m]; omega : n ≤ 8 * k)
    linarith
  have h1 : (1 / 16 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) :=
    calc (1 / 16 : ℝ) * (n : ℝ) * Real.log (n : ℝ)
        = ((n : ℝ) / 8) * ((1 / 2) * Real.log (n : ℝ)) := by ring
      _ ≤ (k : ℝ) * Real.log (k : ℝ) :=
          mul_le_mul hk_real (by linarith) (by positivity) (by positivity)
  have h2 := Real.log_le_log (by exact_mod_cast Nat.pow_pos (by dsimp [k, m]; omega : 0 < k))
    (show ((k ^ k : ℕ) : ℝ) ≤ (classSpeed hypercubeSubgraphClass n : ℝ) by
      exact_mod_cast hk_le_speed)
  rw [Nat.cast_pow, Real.log_pow] at h2; exact h1.trans h2

/-- The class $\mathcal{Q}$ of induced subgraphs of hypercubes is a factorial graph class. -/
theorem isFactorialGraphClass_hypercubeSubgraphClass :
    IsFactorialGraphClass hypercubeSubgraphClass :=
  (isFactorialGraphClass_iff hypercubeSubgraphClass).mpr
    ⟨hasAtMostFactorialSpeed_hypercubeSubgraphClass,
      hasAtLeastFactorialSpeed_hypercubeSubgraphClass⟩

/-- Explicit equivalence of `HypercubeSubgraphSmallConjecture` with smallness of
`hypercubeSubgraphClass` and the concrete factorial bound $c^n n!$. -/
theorem conj_hypercube_small_iff :
    HypercubeSubgraphSmallConjecture ↔
      ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, classSpeed hypercubeSubgraphClass n ≤ c ^ n * n.factorial :=
  hypercubeSubgraphSmallConjecture_iff_isSmall.trans (isSmallGraphClass_iff hypercubeSubgraphClass)

/-- Threefold equivalence for the hypercube small-class conjecture. -/
theorem conj_hypercube_small_tfae :
    List.TFAE
      [HypercubeSubgraphSmallConjecture,
        IsSmallGraphClass hypercubeSubgraphClass,
        ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, classSpeed hypercubeSubgraphClass n ≤ c ^ n * n.factorial] := by
  tfae_have 1 ↔ 2 := hypercubeSubgraphSmallConjecture_iff_isSmall
  tfae_have 2 ↔ 3 := isSmallGraphClass_iff hypercubeSubgraphClass
  tfae_finish

end Hypercubes

/-! ### 2. Locally Bounded Covering and Forest-Free Chordal Bipartite Speed -/

section CoveringAndForestFree

/-- **Locally bounded covering criterion for at-most-factorial speed**: if every labeled graph in
`X` admits a locally `c`-bounded covering by graphs from an isomorphism-closed class `Y` of at
most factorial speed, then `X` also has at most factorial speed. -/
theorem thm_factorial_covering {X Y : GraphClass}
    (hY : IsGraphClass Y) (hY_fact : HasAtMostFactorialSpeed Y) (c : ℕ)
    (hcov : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), X G →
      ∃ (ι : Type) (_ : Finite ι) (V_i : ι → Set (Fin n)) (H_i : ∀ i, SimpleGraph (V_i i)),
        IsLocallyBoundedCovering G V_i H_i c ∧ ∀ i, Y (H_i i)) :
    HasAtMostFactorialSpeed X :=
  hasAtMostFactorialSpeed_of_locallyBoundedCovering hY hY_fact c hcov

/-- **Forest-free chordal bipartite speed theorem**: for every finite forest `F`, the class of
`F`-free chordal bipartite graphs has at most factorial speed. -/
theorem thm_forest_free_chordal_bipartite {W : Type*} [Finite W]
    (F : SimpleGraph W) (hF : F.IsAcyclic) :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree F) :=
  hasAtMostFactorialSpeed_forestFreeChordalBipartite F hF

end CoveringAndForestFree

/-! ### 3. Structural Helpers and Theorem `thm_X` ($X$-Free Chordal Bipartite Graphs) -/

section ChordalBipartiteHelpers

private lemma fin2_eq_iff_ne {a b c : Fin 2} (hab : a ≠ b) : a = c ↔ b ≠ c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma coloring_eq_iff_even_length {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) :
    ∀ {u v : V} (w : G.Walk u v), col u = col v ↔ Even w.length
  | _, _, .nil => by simp
  | _, _, .cons hab rest => by
      rw [Walk.length_cons, Nat.even_add_one, ← coloring_eq_iff_even_length col rest]
      exact fin2_eq_iff_ne (col.valid hab)

private lemma coloring_eq_iff_even_dist {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) {u v : V} (hr : G.Reachable u v) :
    col u = col v ↔ Even (G.dist u v) := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  exact hw ▸ coloring_eq_iff_even_length col w

/-- In a bipartite graph, two vertices reachable from a common vertex `v₀` at distances of the same
parity cannot be adjacent. -/
theorem not_adj_of_reachable_dist_mod_eq {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {v₀ u w : V} (hu : G.Reachable v₀ u) (hw : G.Reachable v₀ w)
    (hmod : G.dist v₀ u % 2 = G.dist v₀ w % 2) : ¬ G.Adj u w := by
  obtain ⟨col⟩ := hbip
  intro hadj
  have h1 := (coloring_eq_iff_even_dist col hu).symm.trans
    (eq_comm.trans ((fin2_eq_iff_ne (col.valid hadj)).trans
      (not_congr (eq_comm.trans (coloring_eq_iff_even_dist col hw)))))
  simp [Nat.even_iff, hmod] at h1; omega

/-- Reachability and distance bounds from both endpoints to `p.getVert k` along any walk `p`. -/
theorem walk_dist_getVert_le {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (k : ℕ), k ≤ p.length →
      (G.Reachable u (p.getVert k) ∧ G.dist u (p.getVert k) ≤ k) ∧
        (G.Reachable (p.getVert k) v ∧ G.dist (p.getVert k) v ≤ p.length - k)
  | _, _, .nil, 0, _ => by simp
  | _, _, .nil, _ + 1, hk => by simp at hk
  | _, _, .cons hab rest, 0, _ => by
      simp only [Walk.getVert_zero, Reachable.refl, dist_self, Nat.zero_le, Nat.sub_zero,
        Walk.length_cons, and_self, true_and]
      exact ⟨(Walk.cons hab rest).reachable, G.dist_le (.cons hab rest)⟩
  | _, _, .cons hab rest, k + 1, hk => by
      simp only [Walk.length_cons] at hk
      obtain ⟨⟨hr1, hd1⟩, hr2, hd2⟩ := walk_dist_getVert_le rest k (by omega)
      simp only [Walk.getVert_cons_succ, Walk.length_cons, Nat.succ_sub_succ_eq_sub]
      obtain ⟨w, hw⟩ := hr1.exists_walk_length_eq_dist
      exact ⟨⟨hab.reachable.trans hr1, (G.dist_le (.cons hab w)).trans (by simp [hw]; omega)⟩,
        hr2, hd2⟩

/-- Any shortest walk (`p.length = G.dist u v`) is chordless. -/
theorem isChordless_of_length_eq_dist {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.length = G.dist u v) : p.IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have adj_consec : ∀ {a b : ℕ}, a < b → b ≤ p.length →
      G.Adj (p.getVert a) (p.getVert b) → b = a + 1 := fun {a b} hlt hble hab ↦ by
    by_contra hne
    obtain ⟨⟨hr1, _⟩, _⟩ := walk_dist_getVert_le p a (by omega)
    obtain ⟨_, hr2, _⟩ := walk_dist_getVert_le p b hble
    obtain ⟨w1, hw1⟩ := hr1.exists_walk_length_eq_dist
    obtain ⟨w2, hw2⟩ := hr2.exists_walk_length_eq_dist
    have htot := G.dist_le (w1.append (.cons hab w2))
    simp only [Walk.length_append, Walk.length_cons, hw1, hw2, ← hp] at htot; omega
  rcases lt_or_gt_of_ne (fun heq ↦ G.ne_of_adj hadj (congrArg p.getVert heq)) with hlt | hgt
  · have hsucc := adj_consec hlt hj hadj; subst hsucc
    exact p.mk_mem_edges_iff_exists.mpr ⟨i, by omega, rfl⟩
  · have hsucc := adj_consec hgt hi hadj.symm; subst hsucc; rw [Sym2.eq_swap]
    exact p.mk_mem_edges_iff_exists.mpr ⟨j, by omega, rfl⟩

/-- Induced graph embeddings preserve chordlessness of walks. -/
theorem isChordless_map_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {u v : V} {p : G.Walk u v} (hp : p.IsChordless) :
    (p.map f.toHom).IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]; intro x y hx hy hadj
  rw [Walk.support_map, List.mem_map] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  rw [Walk.edges_map, List.mem_map]
  exact ⟨s(a, b), hp.mem_edges ha hb (f.map_rel_iff.mp hadj), rfl⟩

private def embeddingCycleGraphOfIsChordless {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hcl : c.IsChordless) : cycleGraph c.length ↪g G where
  toFun i := c.getVert i.val
  inj' _ _ hij := Fin.ext <| hc.getVert_injOn' (by simp; omega) (by simp; omega) hij
  map_rel_iff' {i j} := by
    have h3 : 3 ≤ c.length := hc.three_le_length
    have key {a b : Fin c.length} (hab : (b - a).val = 1) :
        G.Adj (c.getVert a) (c.getVert b) := by
      rcases Nat.lt_or_ge b.val a.val with hlt | hge
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hab
        rw [show a.val = c.length - 1 by omega, show b.val = 0 by omega, Walk.getVert_zero]
        exact c.adj_penultimate hc.not_nil
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hab
        exact (show b.val = a.val + 1 by omega) ▸ c.adj_getVert_succ a.isLt
    refine ⟨fun hadj ↦ ?_, fun hcg ↦ (cycleGraph_adj'.mp hcg).elim (fun h ↦ (key h).symm) key⟩
    obtain ⟨k, _, heq⟩ := c.mk_mem_edges_iff_exists.mp
      (hcl.mem_edges (c.getVert_mem_support i.val) (c.getVert_mem_support j.val) hadj)
    have step {a b : Fin c.length} (ha : c.getVert k = c.getVert a.val)
        (hb : c.getVert (k + 1) = c.getVert b.val) : (b - a).val = 1 := by
      have hka : k = a.val := hc.getVert_injOn' (by simp; omega) (by simp; omega) ha
      rw [hka] at hb
      by_cases hlast : a.val + 1 = c.length
      · rw [hlast, c.getVert_length] at hb
        have := hc.getVert_injOn' (by simp) (by simp; omega) (c.getVert_zero.trans hb)
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
      · have := hc.getVert_injOn' (by simp; omega) (by simp; omega) hb
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    exact cycleGraph_adj'.mpr ((Sym2.eq_iff.mp heq).elim
      (fun ⟨hi, hj⟩ ↦ .inr (step hi hj)) (fun ⟨hj, hi⟩ ↦ .inl (step hj hi)))

/-- Two internally disjoint chordless paths `P` and `Q` between non-adjacent vertices `u ≠ w` of
total length `≥ 6` with no cross-edges contradict chordal bipartiteness. -/
theorem not_isChordalBipartite_of_two_chordless_paths {V : Type*} {G : SimpleGraph V}
    (hcb : G.IsChordalBipartite) {u w : V} (huw_ne : u ≠ w) (huw_nadj : ¬ G.Adj u w)
    {P Q : G.Walk u w} (hP_path : P.IsPath) (hP_cl : P.IsChordless)
    (hQ_path : Q.IsPath) (hQ_cl : Q.IsChordless) (hlen : 6 ≤ P.length + Q.length)
    (hdisj : ∀ x ∈ P.support, x ≠ u → x ≠ w → ∀ y ∈ Q.support, y ≠ u → y ≠ w →
      x ≠ y ∧ ¬ G.Adj x y) : False := by
  let c : G.Walk u u := P.append Q.reverse
  have hc_len : 6 ≤ c.length := by simp [c, hlen]
  have hc_not_nil : c ≠ .nil := fun h ↦ by simp [h] at hc_len
  have htail_mem_ne : ∀ {a b : V} (p : G.Walk a b), p.IsPath →
      ∀ z ∈ p.support.tail, z ∈ p.support ∧ z ≠ a := by
    rintro a b (_ | @⟨a, _, b, _, rest⟩) hp z hz
    · simp at hz
    · have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hz hnd
      exact ⟨List.mem_cons_of_mem a hz, fun heq ↦ hnd.1 (heq ▸ hz)⟩
  have htail_P := htail_mem_ne P hP_path
  have htail_Q : ∀ z ∈ Q.reverse.support.tail, z ∈ Q.support ∧ z ≠ w := fun z hz ↦
    let ⟨h1, h2⟩ := htail_mem_ne Q.reverse hQ_path.reverse z hz
    ⟨(Walk.support_reverse Q ▸ List.mem_reverse).mp h1, h2⟩
  have hc_tail_nodup : c.support.tail.Nodup := by
    have hs : c.support.tail = P.support.tail ++ Q.reverse.support.tail := by
      dsimp only [c]; rw [Walk.support_append]
      rcases P with _ | _; · exact (huw_ne rfl).elim
      · rfl
    rw [hs, List.nodup_append]
    refine ⟨hP_path.support_nodup.tail, hQ_path.reverse.support_nodup.tail,
      fun z hzP _ hzQ heq ↦ ?_⟩
    subst heq; exact (hdisj z (htail_P z hzP).1 (htail_P z hzP).2 (htail_Q z hzQ).2
      z (htail_Q z hzQ).1 (htail_P z hzP).2 (htail_Q z hzQ).2).1 rfl
  have hc_edges_nodup : c.edges.Nodup := by
    dsimp only [c]; rw [Walk.edges_append, List.nodup_append]
    refine ⟨hP_path.isTrail.edges_nodup, hQ_path.reverse.isTrail.edges_nodup,
      fun e heP _ heQ heq ↦ ?_⟩
    subst heq; rw [Walk.edges_reverse, List.mem_reverse] at heQ
    induction e with | h x₁ x₂ =>
    have hadj := Walk.adj_of_mem_edges P heP
    have hside : ∀ {x}, x ∈ P.support → x ∈ Q.support → x = u ∨ x = w := fun hxP hxQ ↦ by
      by_contra h; push Not at h; exact (hdisj _ hxP h.1 h.2 _ hxQ h.1 h.2).1 rfl
    rcases hside (Walk.fst_mem_support_of_mem_edges P heP)
      (Walk.fst_mem_support_of_mem_edges Q heQ) with rfl | rfl <;>
      rcases hside (Walk.snd_mem_support_of_mem_edges P heP)
        (Walk.snd_mem_support_of_mem_edges Q heQ) with rfl | rfl
    · exact G.ne_of_adj hadj rfl
    · exact huw_nadj hadj
    · exact huw_nadj hadj.symm
    · exact G.ne_of_adj hadj rfl
  have hc_cycle : c.IsCycle :=
    (Walk.isCycle_def c).mpr ⟨⟨hc_edges_nodup⟩, hc_not_nil, hc_tail_nodup⟩
  have hc_cl : c.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]; intro a b ha hb hadj
    have hmem : ∀ z ∈ c.support, z ∈ P.support ∨ z ∈ Q.support := fun z hz ↦ by
      dsimp only [c] at hz; rw [Walk.support_append, List.mem_append] at hz
      exact hz.elim Or.inl fun hzQ ↦ Or.inr (htail_Q z hzQ).1
    have hno : ∀ {x y}, x ∈ P.support → x ∉ Q.support → y ∈ Q.support → y ∉ P.support →
        G.Adj x y → False := fun hxP hxQ hyQ hyP hxy ↦
      (hdisj _ hxP (fun h ↦ hxQ (h ▸ Q.start_mem_support))
        (fun h ↦ hxQ (h ▸ Q.end_mem_support)) _ hyQ
        (fun h ↦ hyP (h ▸ P.start_mem_support)) (fun h ↦ hyP (h ▸ P.end_mem_support))).2 hxy
    by_cases haP : a ∈ P.support <;> by_cases hbP : b ∈ P.support
    · dsimp only [c]; rw [Walk.edges_append, List.mem_append]
      exact Or.inl (hP_cl.mem_edges haP hbP hadj)
    · have hbQ := (hmem b hb).resolve_left hbP
      by_cases haQ : a ∈ Q.support
      · dsimp only [c]; rw [Walk.edges_append, List.mem_append, Walk.edges_reverse,
          List.mem_reverse]
        exact Or.inr (hQ_cl.mem_edges haQ hbQ hadj)
      · exact False.elim (hno haP haQ hbQ hbP hadj)
    · have haQ := (hmem a ha).resolve_left haP
      by_cases hbQ : b ∈ Q.support
      · dsimp only [c]; rw [Walk.edges_append, List.mem_append, Walk.edges_reverse,
          List.mem_reverse]
        exact Or.inr (hQ_cl.mem_edges haQ hbQ hadj)
      · exact False.elim (hno hbP hbQ haQ haP hadj.symm)
    · dsimp only [c]; rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse]
      exact Or.inr (hQ_cl.mem_edges ((hmem a ha).resolve_left haP)
        ((hmem b hb).resolve_left hbP) hadj)
  exact (hcb.isEmpty_cycleGraph_embedding hc_len).false
    (embeddingCycleGraphOfIsChordless hc_cycle hc_cl)

/-- A chordless path `P` of length `≥ 4` between non-adjacent vertices `u ≠ w` together with a
common neighbor `y` non-adjacent to all internal vertices of `P` contradicts chordal
bipartiteness. -/
theorem not_isChordalBipartite_of_chordless_path_and_common_adj {V : Type*}
    {G : SimpleGraph V} (hcb : G.IsChordalBipartite) {u w y : V} (huw_ne : u ≠ w)
    (huw_nadj : ¬ G.Adj u w) (huy : G.Adj u y) (hwy : G.Adj w y) {P : G.Walk u w}
    (hP_path : P.IsPath) (hP_cl : P.IsChordless) (hlen : 4 ≤ P.length)
    (hdisj : ∀ z ∈ P.support, z ≠ u → z ≠ w → z ≠ y ∧ ¬ G.Adj z y) : False := by
  let Q : G.Walk u w := .cons huy (.cons hwy.symm .nil)
  have hQ_path : Q.IsPath := by
    simp [Q, Walk.isPath_def, G.ne_of_adj huy, G.ne_of_adj hwy.symm, huw_ne]
  have hQ_cl : Q.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]; intro a b ha hb hadj
    simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ha hb
    simp only [Q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (G.ne_of_adj hadj rfl).elim
    · exact Or.inl rfl
    · exact (huw_nadj hadj).elim
    · exact Or.inl Sym2.eq_swap
    · exact (G.ne_of_adj hadj rfl).elim
    · exact Or.inr rfl
    · exact (huw_nadj hadj.symm).elim
    · exact Or.inr Sym2.eq_swap
    · exact (G.ne_of_adj hadj rfl).elim
  exact not_isChordalBipartite_of_two_chordless_paths hcb huw_ne huw_nadj hP_path hP_cl hQ_path
    hQ_cl (by dsimp [Q]; omega) fun z hz hzu hzw t ht htu htw ↦ by
      simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with rfl | rfl | rfl
      exacts [(htu rfl).elim, hdisj z hz hzu hzw, (htw rfl).elim]

private def pathGraphWalk (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n), (pathGraph n).Walk ⟨0, by omega⟩ ⟨k, hk⟩
  | 0, _ => .nil
  | k + 1, hk => (pathGraphWalk n k (by omega)).concat (pathGraph_adj.mpr (Or.inl rfl))

/-- An induced embedding of `pathGraph (m + 1)` into `G` yields a chordless path of length `m`
from `φ 0` to `φ m`. -/
theorem exists_chordless_walk_of_pathGraph_embedding {V : Type*} {G : SimpleGraph V}
    {m : ℕ} (φ : pathGraph (m + 1) ↪g G) :
    ∃ Q : G.Walk (φ ⟨0, by omega⟩) (φ ⟨m, by omega⟩),
      Q.IsPath ∧ Q.IsChordless ∧ Q.length = m ∧
        ∀ z ∈ Q.support, ∃ i : Fin (m + 1), z = φ i := by
  let w₀ := pathGraphWalk (m + 1) m (by omega)
  have hw₀_props : ∀ (k : ℕ) (hk : k < m + 1),
      (pathGraphWalk (m + 1) k hk).length = k ∧
        (∀ i ∈ (pathGraphWalk (m + 1) k hk).support, i.val ≤ k) ∧
          (pathGraphWalk (m + 1) k hk).IsPath := by
    intro k; induction k with
    | zero => intro _; simp [pathGraphWalk]
    | succ k ih =>
      intro hk; obtain ⟨hlen, hle, hpath⟩ := ih (by omega)
      refine ⟨by dsimp only [pathGraphWalk]; rw [Walk.length_concat, hlen], fun i hi ↦ ?_, ?_⟩
      · simp only [pathGraphWalk, Walk.support_concat, List.mem_append, List.mem_singleton] at hi
        exact hi.elim (fun hi' ↦ (hle i hi').trans (Nat.le_succ k)) (fun h ↦ h ▸ le_rfl)
      · rw [Walk.isPath_def, pathGraphWalk, Walk.support_concat, List.nodup_append]
        refine ⟨hpath.support_nodup, List.nodup_singleton _, fun i hi j hj heq ↦ ?_⟩
        subst heq; rw [List.mem_singleton] at hj; subst hj
        have h1 := hle ⟨k + 1, hk⟩ hi; dsimp at h1; omega
  have hval_bound : ∀ {a b : Fin (m + 1)} (p : (pathGraph (m + 1)).Walk a b),
      b.val ≤ a.val + p.length := by
    intro a b p; induction p with
    | nil => simp
    | @cons _ _ _ hxy _ ih => rcases pathGraph_adj.mp hxy with h | h <;> simp <;> omega
  obtain ⟨hw₀_len, _, hw₀_path⟩ := hw₀_props m (by omega)
  have hw₀_dist : w₀.length = (pathGraph (m + 1)).dist ⟨0, by omega⟩ ⟨m, by omega⟩ := by
    refine le_antisymm ?_ ((pathGraph (m + 1)).dist_le w₀)
    obtain ⟨p, hp⟩ := w₀.reachable.exists_walk_length_eq_dist
    have hb := hval_bound p; dsimp at hb; rw [hw₀_len, ← hp]; simpa using hb
  let Q := w₀.map φ.toHom
  refine ⟨Q, hw₀_path.map φ.injective, isChordless_map_embedding φ
    (isChordless_of_length_eq_dist hw₀_dist), by dsimp only [Q]; rw [Walk.length_map, hw₀_len],
    fun z hz ↦ ?_⟩
  dsimp only [Q] at hz; rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨i, _, rfl⟩ := hz; exact ⟨i, rfl⟩

/-- Any two distinct non-adjacent vertices `u, w` each having a neighbor in the radius-`k` BFS ball
around `v₀` are connected by a chordless path of length `≥ 2` whose internal vertices lie in that
radius-`k` ball. -/
theorem exists_chordless_path_through_ball {V : Type*} {G : SimpleGraph V}
    (v₀ : V) (k : ℕ) {u w : V} (huw_ne : u ≠ w) (huw_nadj : ¬ G.Adj u w)
    (hu : ∃ a', G.Reachable v₀ a' ∧ G.dist v₀ a' ≤ k ∧ G.Adj a' u)
    (hw : ∃ b', G.Reachable v₀ b' ∧ G.dist v₀ b' ≤ k ∧ G.Adj b' w) :
    ∃ P : G.Walk u w, P.IsPath ∧ P.IsChordless ∧ 2 ≤ P.length ∧
      ∀ z ∈ P.support, z ≠ u → z ≠ w → G.Reachable v₀ z ∧ G.dist v₀ z ≤ k := by
  classical
  let M : Set V := {z | G.Reachable v₀ z ∧ G.dist v₀ z ≤ k} ∪ {u, w}
  have hv₀M : v₀ ∈ M := Or.inl ⟨Reachable.refl v₀, by simp⟩
  have huM : u ∈ M := Or.inr (Or.inl rfl); have hwM : w ∈ M := Or.inr (Or.inr rfl)
  have reach_of_step : ∀ {x : V} (hxM : x ∈ M),
      (∃ y, G.Reachable v₀ y ∧ G.dist v₀ y ≤ k ∧ G.Adj y x) →
        (G.induce M).Reachable ⟨v₀, hv₀M⟩ ⟨x, hxM⟩ := by
    rintro x hxM ⟨y, hy_r, hy_d, hyx⟩
    obtain ⟨wy, hwy⟩ := hy_r.exists_walk_length_eq_dist
    have hsub : ∀ z ∈ wy.support, z ∈ M := fun z hz ↦ by
      obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      obtain ⟨⟨hzr, _⟩, _⟩ := walk_dist_getVert_le wy r hr
      exact Or.inl ⟨hzr, by omega⟩
    exact (wy.induce M hsub).reachable.trans
      (Adj.reachable (G := G.induce M) (u := ⟨y, Or.inl ⟨hy_r, hy_d⟩⟩) (v := ⟨x, hxM⟩) hyx)
  obtain ⟨PM, hPM_len⟩ :=
    ((reach_of_step huM hu).symm.trans (reach_of_step hwM hw)).exists_walk_length_eq_dist
  let QM := PM.bypass
  have hQM_len : QM.length = (G.induce M).dist ⟨u, huM⟩ ⟨w, hwM⟩ :=
    le_antisymm ((Walk.length_bypass_le_length PM).trans (le_of_eq hPM_len))
      ((G.induce M).dist_le QM)
  let emb : G.induce M ↪g G := Embedding.induce M
  let P : G.Walk u w := QM.map emb.toHom
  have hP_len2 : 2 ≤ P.length := by
    rw [show P.length = QM.length from Walk.length_map _ _]; by_contra hlt
    rcases (by omega : QM.length = 0 ∨ QM.length = 1) with h0 | h1
    · exact huw_ne (Subtype.ext_iff.mp (Walk.eq_of_length_eq_zero h0))
    · refine huw_nadj ?_; have := QM.adj_getVert_succ (i := 0) (by omega)
      rwa [Walk.getVert_zero, show (0 : ℕ) + 1 = QM.length by omega, Walk.getVert_length] at this
  refine ⟨P, (Walk.bypass_isPath PM).map emb.injective,
    isChordless_map_embedding emb (isChordless_of_length_eq_dist hQM_len), hP_len2,
    fun z hz hzu hzw ↦ ?_⟩
  change z ∈ (QM.map emb.toHom).support at hz
  rw [Walk.support_map, List.mem_map] at hz; obtain ⟨⟨z', hz'M⟩, _, rfl⟩ := hz
  rcases hz'M with hball | (rfl | rfl)
  exacts [hball, (hzu rfl).elim, (hzw rfl).elim]

private lemma not_isInducedSubgraphFree_of_bipartite {V α : Type*} [LinearOrder α]
    {G : SimpleGraph V} {F : SimpleGraph α} {A B : Set V}
    (hA : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w) (hB : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w)
    (hdisj : Disjoint A B) (side : α → Bool) (hF_bip : ∀ i j, side i = side j → ¬ F.Adj i j)
    (g : α → V) (hside : ∀ i, if side i then g i ∈ A else g i ∈ B)
    (hinj_same : ∀ i j, i < j → side i = side j → g i ≠ g j)
    (hadj_cross : ∀ i j, side i = true → side j = false → (G.Adj (g i) (g j) ↔ F.Adj i j)) :
    ¬ G.IsInducedSubgraphFree F := by
  rw [SimpleGraph.isInducedSubgraphFree_iff, not_isEmpty_iff]
  refine ⟨⟨⟨g, fun i j hij ↦ ?_⟩, fun {i j} ↦ ?_⟩⟩
  · by_cases hs : side i = side j
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      exacts [(hinj_same i j hlt hs hij).elim, rfl, (hinj_same j i hgt hs.symm hij.symm).elim]
    · have hi := hside i; have hj := hside j
      cases hsi : side i <;> cases hsj : side j <;> simp only [hsi, hsj] at hi hj
      · exact absurd (hsi.trans hsj.symm) hs
      · exact (Set.disjoint_left.mp hdisj hj (hij ▸ hi)).elim
      · exact (Set.disjoint_left.mp hdisj hi (hij.symm ▸ hj)).elim
      · exact absurd (hsi.trans hsj.symm) hs
  · change G.Adj (g i) (g j) ↔ F.Adj i j
    have hi := hside i; have hj := hside j
    cases hsi : side i <;> cases hsj : side j <;> simp only [hsi, hsj] at hi hj
    · exact iff_of_false (hB _ hi _ hj) (hF_bip i j (hsi.trans hsj.symm))
    · exact (G.adj_comm _ _).trans ((hadj_cross j i hsj hsi).trans (F.adj_comm j i))
    · exact hadj_cross i j hsi hsj
    · exact iff_of_false (hA _ hi _ hj) (hF_bip i j (hsi.trans hsj.symm))

private def side7X : Fin 7 → Bool
  | 0 | 2 | 5 | 6 => true | 1 | 3 | 4 => false

private def side7YZ : Fin 7 → Bool
  | 0 | 2 | 5 => true | 1 | 3 | 4 | 6 => false

private def vec7 {V : Type*} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V) : Fin 7 → V
  | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | 5 => v₅ | 6 => v₆

private lemma not_isInducedSubgraphFree_graphX_of_bipartite {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hA : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w) (hB : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w)
    (hdisj : Disjoint A B) {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (hv₀ : v₀ ∈ A) (hv₂ : v₂ ∈ A) (hv₅ : v₅ ∈ A) (hv₆ : v₆ ∈ A)
    (hv₁ : v₁ ∈ B) (hv₃ : v₃ ∈ B) (hv₄ : v₄ ∈ B)
    (hne02 : v₀ ≠ v₂) (hne05 : v₀ ≠ v₅) (hne06 : v₀ ≠ v₆)
    (hne25 : v₂ ≠ v₅) (hne26 : v₂ ≠ v₆) (hne56 : v₅ ≠ v₆)
    (hne13 : v₁ ≠ v₃) (hne14 : v₁ ≠ v₄) (hne34 : v₃ ≠ v₄)
    (he01 : G.Adj v₀ v₁) (he12 : G.Adj v₁ v₂) (he23 : G.Adj v₂ v₃) (he30 : G.Adj v₃ v₀)
    (he24 : G.Adj v₂ v₄) (he45 : G.Adj v₄ v₅) (he46 : G.Adj v₄ v₆)
    (hn04 : ¬ G.Adj v₀ v₄) (hn51 : ¬ G.Adj v₅ v₁) (hn53 : ¬ G.Adj v₅ v₃)
    (hn61 : ¬ G.Adj v₆ v₁) (hn63 : ¬ G.Adj v₆ v₃) :
    ¬ G.IsInducedSubgraphFree graphX := by
  refine not_isInducedSubgraphFree_of_bipartite hA hB hdisj side7X
    (by decide) (vec7 v₀ v₁ v₂ v₃ v₄ v₅ v₆)
    (fun i ↦ by fin_cases i <;> simp [side7X, vec7, hv₀, hv₁, hv₂, hv₃, hv₄, hv₅, hv₆])
    (fun i j hij hs ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (by revert hij; decide) | exact False.elim (by revert hs; decide)
        | exact hne02 | exact hne05 | exact hne06 | exact hne25 | exact hne26 | exact hne56
        | exact hne13 | exact hne14 | exact hne34)
    (fun i j hi hj ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (by revert hi; decide) | exact False.elim (by revert hj; decide)
        | exact iff_of_true he01 (by decide) | exact iff_of_true he30.symm (by decide)
        | exact iff_of_true he12.symm (by decide) | exact iff_of_true he23 (by decide)
        | exact iff_of_true he24 (by decide) | exact iff_of_true he45.symm (by decide)
        | exact iff_of_true he46.symm (by decide) | exact iff_of_false hn04 (by decide)
        | exact iff_of_false hn51 (by decide) | exact iff_of_false hn53 (by decide)
        | exact iff_of_false hn61 (by decide) | exact iff_of_false hn63 (by decide))

/-- Bipartite witness constructor refuting `G.IsInducedSubgraphFree graphY`. -/
theorem not_isInducedSubgraphFree_graphY_of_bipartite {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hA : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w) (hB : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w)
    (hdisj : Disjoint A B) {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (hv₀ : v₀ ∈ A) (hv₂ : v₂ ∈ A) (hv₅ : v₅ ∈ A)
    (hv₁ : v₁ ∈ B) (hv₃ : v₃ ∈ B) (hv₄ : v₄ ∈ B) (hv₆ : v₆ ∈ B)
    (hne02 : v₀ ≠ v₂) (hne05 : v₀ ≠ v₅) (hne25 : v₂ ≠ v₅)
    (hne13 : v₁ ≠ v₃) (hne14 : v₁ ≠ v₄) (hne16 : v₁ ≠ v₆)
    (hne34 : v₃ ≠ v₄) (hne36 : v₃ ≠ v₆) (hne46 : v₄ ≠ v₆)
    (he01 : G.Adj v₀ v₁) (he12 : G.Adj v₁ v₂) (he23 : G.Adj v₂ v₃) (he30 : G.Adj v₃ v₀)
    (he45 : G.Adj v₄ v₅) (he56 : G.Adj v₅ v₆)
    (hn04 : ¬ G.Adj v₀ v₄) (hn06 : ¬ G.Adj v₀ v₆) (hn24 : ¬ G.Adj v₂ v₄)
    (hn26 : ¬ G.Adj v₂ v₆) (hn51 : ¬ G.Adj v₅ v₁) (hn53 : ¬ G.Adj v₅ v₃) :
    ¬ G.IsInducedSubgraphFree graphY := by
  refine not_isInducedSubgraphFree_of_bipartite hA hB hdisj side7YZ
    (by decide) (vec7 v₀ v₁ v₂ v₃ v₄ v₅ v₆)
    (fun i ↦ by fin_cases i <;> simp [side7YZ, vec7, hv₀, hv₁, hv₂, hv₃, hv₄, hv₅, hv₆])
    (fun i j hij hs ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (by revert hij; decide) | exact False.elim (by revert hs; decide)
        | exact hne02 | exact hne05 | exact hne25 | exact hne13 | exact hne14 | exact hne16
        | exact hne34 | exact hne36 | exact hne46)
    (fun i j hi hj ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (by revert hi; decide) | exact False.elim (by revert hj; decide)
        | exact iff_of_true he01 (by decide) | exact iff_of_true he30.symm (by decide)
        | exact iff_of_true he12.symm (by decide) | exact iff_of_true he23 (by decide)
        | exact iff_of_true he45.symm (by decide) | exact iff_of_true he56 (by decide)
        | exact iff_of_false hn04 (by decide) | exact iff_of_false hn06 (by decide)
        | exact iff_of_false hn24 (by decide) | exact iff_of_false hn26 (by decide)
        | exact iff_of_false hn51 (by decide) | exact iff_of_false hn53 (by decide))

/-- Bipartite witness constructor refuting `G.IsInducedSubgraphFree graphZ`. -/
theorem not_isInducedSubgraphFree_graphZ_of_bipartite {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hA : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w) (hB : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w)
    (hdisj : Disjoint A B) {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (hv₀ : v₀ ∈ A) (hv₂ : v₂ ∈ A) (hv₅ : v₅ ∈ A)
    (hv₁ : v₁ ∈ B) (hv₃ : v₃ ∈ B) (hv₄ : v₄ ∈ B) (hv₆ : v₆ ∈ B)
    (hne02 : v₀ ≠ v₂) (hne05 : v₀ ≠ v₅) (hne25 : v₂ ≠ v₅)
    (hne13 : v₁ ≠ v₃) (hne14 : v₁ ≠ v₄) (hne16 : v₁ ≠ v₆)
    (hne34 : v₃ ≠ v₄) (hne36 : v₃ ≠ v₆) (hne46 : v₄ ≠ v₆)
    (he01 : G.Adj v₀ v₁) (he12 : G.Adj v₁ v₂) (he23 : G.Adj v₂ v₃) (he30 : G.Adj v₃ v₀)
    (he24 : G.Adj v₂ v₄) (he45 : G.Adj v₄ v₅) (he56 : G.Adj v₅ v₆)
    (hn04 : ¬ G.Adj v₀ v₄) (hn06 : ¬ G.Adj v₀ v₆) (hn26 : ¬ G.Adj v₂ v₆)
    (hn51 : ¬ G.Adj v₅ v₁) (hn53 : ¬ G.Adj v₅ v₃) :
    ¬ G.IsInducedSubgraphFree graphZ := by
  refine not_isInducedSubgraphFree_of_bipartite hA hB hdisj side7YZ
    (by decide) (vec7 v₀ v₁ v₂ v₃ v₄ v₅ v₆)
    (fun i ↦ by fin_cases i <;> simp [side7YZ, vec7, hv₀, hv₁, hv₂, hv₃, hv₄, hv₅, hv₆])
    (fun i j hij hs ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (by revert hij; decide) | exact False.elim (by revert hs; decide)
        | exact hne02 | exact hne05 | exact hne25 | exact hne13 | exact hne14 | exact hne16
        | exact hne34 | exact hne36 | exact hne46)
    (fun i j hi hj ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (by revert hi; decide) | exact False.elim (by revert hj; decide)
        | exact iff_of_true he01 (by decide) | exact iff_of_true he30.symm (by decide)
        | exact iff_of_true he12.symm (by decide) | exact iff_of_true he23 (by decide)
        | exact iff_of_true he24 (by decide) | exact iff_of_true he45.symm (by decide)
        | exact iff_of_true he56 (by decide) | exact iff_of_false hn04 (by decide)
        | exact iff_of_false hn06 (by decide) | exact iff_of_false hn26 (by decide)
        | exact iff_of_false hn51 (by decide) | exact iff_of_false hn53 (by decide))

/-- Vertex-pair symmetric difference within a connected component equals symmetric difference in the
ambient graph. -/
theorem symmDiffPair_induce_connectedComponent {V : Type*} {H : SimpleGraph V}
    (C : H.ConnectedComponent) (u w : C.supp) :
    (H.induce C.supp).symmDiffPair u w = H.symmDiffPair u.1 w.1 := by
  have himg : Subtype.val ''
      {z : C.supp | z ≠ u ∧ z ≠ w ∧ ((H.induce C.supp).Adj u z ↔ ¬ (H.induce C.supp).Adj w z)} =
      {z : V | z ≠ u.1 ∧ z ≠ w.1 ∧ (H.Adj u.1 z ↔ ¬ H.Adj w.1 z)} := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    refine ⟨fun ⟨_, _, ⟨h1, h2, h3⟩, hza⟩ ↦ hza ▸ ⟨fun h ↦ h1 (Subtype.ext h),
      fun h ↦ h2 (Subtype.ext h), h3⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
    have hzC : z ∈ C.supp := by
      by_cases huz : H.Adj u.1 z
      · exact (C.mem_supp_iff z).mpr
          ((C.mem_supp_iff u.1).mp u.2 ▸ ConnectedComponent.sound (Adj.reachable (G := H) huz.symm))
      · have hwz : H.Adj w.1 z := by tauto
        exact (C.mem_supp_iff z).mpr
          ((C.mem_supp_iff w.1).mp w.2 ▸ ConnectedComponent.sound (Adj.reachable (G := H) hwz.symm))
    exact ⟨z, hzC, ⟨fun h ↦ h1 (congrArg Subtype.val h), fun h ↦ h2 (congrArg Subtype.val h), h3⟩,
      rfl⟩
  rw [symmDiffPair_def, symmDiffPair_def, ← himg,
    Set.ncard_image_of_injective _ Subtype.val_injective]

end ChordalBipartiteHelpers

section TheoremX

private lemma isInducedSubgraphFree_path12_bfs_layers {V : Type*} {G : SimpleGraph V}
    (hcb : G.IsChordalBipartite) (hX : G.IsInducedSubgraphFree graphX) (v₀ : V) (d₀ : ℕ) :
    (G.induce {u : V | G.Reachable v₀ u ∧ (G.dist v₀ u = d₀ ∨ G.dist v₀ u = d₀ + 1)})
      |>.IsInducedSubgraphFree (pathGraph 12) := by
  classical
  let S : ℕ → Set V := fun k ↦ {u : V | G.Reachable v₀ u ∧ G.dist v₀ u = k}
  let L : Set V := {u : V | G.Reachable v₀ u ∧ (G.dist v₀ u = d₀ ∨ G.dist v₀ u = d₀ + 1)}
  rw [SimpleGraph.isInducedSubgraphFree_iff]
  refine ⟨fun f₀ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d₀ with rfl | hd₀
  · have hstar : ∀ (i : Fin 12) (hi : i.val + 1 < 12),
        (f₀ i).1 = v₀ ∨ (f₀ ⟨i.val + 1, hi⟩).1 = v₀ := fun i hi ↦ by
      have hadj : G.Adj (f₀ i).1 (f₀ ⟨i.val + 1, hi⟩).1 :=
        f₀.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
      rcases (f₀ i).2.2 with h0 | h1 <;> rcases (f₀ ⟨i.val + 1, hi⟩).2.2 with h0' | h1'
      · obtain ⟨w, hw⟩ := (f₀ i).2.1.exists_walk_length_eq_dist
        exact Or.inl (Walk.eq_of_length_eq_zero (hw.trans h0)).symm
      · obtain ⟨w, hw⟩ := (f₀ i).2.1.exists_walk_length_eq_dist
        exact Or.inl (Walk.eq_of_length_eq_zero (hw.trans h0)).symm
      · obtain ⟨w, hw⟩ := (f₀ ⟨i.val + 1, hi⟩).2.1.exists_walk_length_eq_dist
        exact Or.inr (Walk.eq_of_length_eq_zero (hw.trans h0')).symm
      · exact False.elim (not_adj_of_reachable_dist_mod_eq hcb.isBipartite
          (f₀ i).2.1 (f₀ ⟨i.val + 1, hi⟩).2.1 (by rw [h1, h1']) hadj)
    rcases hstar 0 (by decide) with h01 | h01 <;> rcases hstar 2 (by decide) with h23 | h23
    · have := f₀.injective (Subtype.ext (h01.trans h23.symm)); revert this; decide
    · have := f₀.injective (Subtype.ext (h01.trans h23.symm)); revert this; decide
    · have := f₀.injective (Subtype.ext (h01.trans h23.symm)); revert this; decide
    · have := f₀.injective (Subtype.ext (h01.trans h23.symm)); revert this; decide
  · have hstep_alt : ∀ (g : pathGraph 12 ↪g G.induce L) (k : ℕ) (hk : k + 1 < 12),
        ((g ⟨k, by omega⟩).1 ∈ S (d₀ + 1) ↔ (g ⟨k + 1, hk⟩).1 ∈ S d₀) ∧
          ((g ⟨k, by omega⟩).1 ∈ S d₀ ↔ (g ⟨k + 1, hk⟩).1 ∈ S (d₀ + 1)) := fun g k hk ↦ by
      have hadj : G.Adj (g ⟨k, by omega⟩).1 (g ⟨k + 1, hk⟩).1 :=
        g.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
      have hne_same : ∀ m, (g ⟨k, by omega⟩).1 ∈ S m → (g ⟨k + 1, hk⟩).1 ∈ S m → False :=
        fun m ⟨hr1, hd1⟩ ⟨hr2, hd2⟩ ↦ not_adj_of_reachable_dist_mod_eq hcb.isBipartite
          hr1 hr2 (by rw [hd1, hd2]) hadj
      rcases (g ⟨k, by omega⟩).2.2 with ha | ha <;> rcases (g ⟨k + 1, hk⟩).2.2 with hb | hb
      · exact False.elim (hne_same d₀ ⟨(g ⟨k, _⟩).2.1, ha⟩ ⟨(g ⟨k + 1, hk⟩).2.1, hb⟩)
      · simp [S, (g ⟨k, by omega⟩).2.1, (g ⟨k + 1, hk⟩).2.1, ha, hb]
      · simp [S, (g ⟨k, by omega⟩).2.1, (g ⟨k + 1, hk⟩).2.1, ha, hb]
      · exact False.elim (hne_same (d₀ + 1) ⟨(g ⟨k, _⟩).2.1, ha⟩ ⟨(g ⟨k + 1, hk⟩).2.1, hb⟩)
    have hex_f : ∃ f : pathGraph 12 ↪g G.induce L, (f 0).1 ∈ S (d₀ + 1) := by
      rcases (f₀ 0).2.2 with h0 | h1
      · refine ⟨f₀.comp (TauCeti.pathGraphRevIso 12).toEmbedding, ?_⟩
        have hpar : ∀ (k : ℕ) (hk : k < 12),
            (f₀ ⟨k, hk⟩).1 ∈ S (if k % 2 = 0 then d₀ else d₀ + 1) := by
          intro k; induction k with
          | zero => intro _; exact ⟨(f₀ 0).2.1, h0⟩
          | succ k ih =>
            intro hk; have hprev := ih (by omega)
            obtain ⟨h_odd, h_even⟩ := hstep_alt f₀ k hk
            by_cases he : k % 2 = 0
            · simp only [he, ↓reduceIte] at hprev
              simp only [show (k + 1) % 2 ≠ 0 by omega, ↓reduceIte]; exact h_even.mp hprev
            · simp only [he, ↓reduceIte] at hprev
              simp only [show (k + 1) % 2 = 0 by omega, ↓reduceIte]; exact h_odd.mp hprev
        change (f₀ ((TauCeti.pathGraphRevIso 12) 0)).1 ∈ S (d₀ + 1)
        have hrev0 : (TauCeti.pathGraphRevIso 12) 0 = 11 := by
          rw [TauCeti.pathGraphRevIso_apply]; decide
        rw [hrev0]; exact hpar 11 (by omega)
      · exact ⟨f₀, ⟨(f₀ 0).2.1, h1⟩⟩
    obtain ⟨f, hf0⟩ := hex_f
    have hf_layer : ∀ i : Fin 12,
        (Even i.val → (f i).1 ∈ S (d₀ + 1)) ∧ (Odd i.val → (f i).1 ∈ S d₀) := by
      intro ⟨k, hk⟩; induction k with
      | zero => simp [hf0]
      | succ k ih =>
        obtain ⟨ih_e, ih_o⟩ := ih (by omega)
        obtain ⟨h1, h2⟩ := hstep_alt f k hk
        exact ⟨fun he ↦ h2.mp (ih_o (by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at he)),
          fun ho ↦ h1.mp (ih_e (by rwa [Nat.odd_add_one, Nat.not_odd_iff_even] at ho))⟩
    let x : Fin 12 → V := fun i ↦ (f i).1
    have hx_inj : Function.Injective x := fun i j h ↦ f.injective (Subtype.ext h)
    have hx_adj : ∀ i j : Fin 12, G.Adj (x i) (x j) ↔ (pathGraph 12).Adj i j :=
      fun _ _ ↦ f.map_rel_iff
    have hx_odd : ∀ i : Fin 12, Odd i.val → x i ∈ S d₀ := fun i hi ↦ (hf_layer i).2 hi
    have hx_even : ∀ i : Fin 12, Even i.val → x i ∈ S (d₀ + 1) := fun i hi ↦ (hf_layer i).1 hi
    have hcommon_prev : ∀ {u w y : V}, u ∈ S d₀ → w ∈ S d₀ → u ≠ w → y ∈ S (d₀ + 1) →
        G.Adj u y → G.Adj w y → ∃ a ∈ S (d₀ - 1), G.Adj a u ∧ G.Adj a w := by
      intro u w y hu hw huw hy huy hwy
      have hu_nadj : ¬ G.Adj u w :=
        not_adj_of_reachable_dist_mod_eq hcb.isBipartite hu.1 hw.1 (by rw [hu.2, hw.2])
      obtain ⟨pu, hpu_adj, hpu_d⟩ := exists_adj_dist_pred_of_reachable_ne hu.1
        (fun heq ↦ by subst heq; simp [S] at hu; omega)
      obtain ⟨pw, hpw_adj, hpw_d⟩ := exists_adj_dist_pred_of_reachable_ne hw.1
        (fun heq ↦ by subst heq; simp [S] at hw; omega)
      obtain ⟨P, hP_path, hP_cl, hP_len2, hP_int⟩ :=
        exists_chordless_path_through_ball v₀ (d₀ - 1) huw hu_nadj
          ⟨pu, hu.1.trans hpu_adj.symm.reachable, by rw [hu.2] at hpu_d; omega, hpu_adj⟩
          ⟨pw, hw.1.trans hpw_adj.symm.reachable, by rw [hw.2] at hpw_d; omega, hpw_adj⟩
      by_cases hlen4 : 4 ≤ P.length
      · refine False.elim (not_isChordalBipartite_of_chordless_path_and_common_adj hcb huw hu_nadj
          huy hwy hP_path hP_cl hlen4 fun z hz hzu hzw ↦ ?_)
        obtain ⟨hzr, hzd⟩ := hP_int z hz hzu hzw
        refine ⟨fun heq ↦ by subst heq; have := hy.2; omega, fun hadj_zy ↦ ?_⟩
        obtain ⟨wz, hwz⟩ := hzr.exists_walk_length_eq_dist
        have := G.dist_le (wz.concat hadj_zy)
        simp only [Walk.length_concat, hwz, hy.2] at this; omega
      · obtain ⟨col⟩ := hcb.isBipartite
        have heven : Even P.length := by
          rw [← coloring_eq_iff_even_length col P]
          have hmod : Even (G.dist v₀ u) ↔ Even (G.dist v₀ w) := by rw [hu.2, hw.2]
          by_cases he : Even (G.dist v₀ u)
          · exact ((coloring_eq_iff_even_dist col hu.1).mpr he).symm.trans
              ((coloring_eq_iff_even_dist col hw.1).mpr (hmod.mp he))
          · have hnu := mt (coloring_eq_iff_even_dist col hu.1).mp he
            have hnw := mt (coloring_eq_iff_even_dist col hw.1).mp (mt hmod.mpr he)
            generalize col v₀ = c₀ at hnu hnw; generalize col u = cu at hnu
            generalize col w = cw at hnw
            fin_cases c₀ <;> fin_cases cu <;> fin_cases cw <;> simp_all
        have hlen_eq : P.length = 2 := by obtain ⟨m, hm⟩ := heven; omega
        let a := P.getVert 1
        have hau : G.Adj u a := by simpa [a] using P.adj_getVert_succ (i := 0) (by omega)
        have haw : G.Adj a w := by
          have h := P.adj_getVert_succ (i := 1) (by omega)
          rwa [show 1 + 1 = P.length by omega, Walk.getVert_length] at h
        have ha_int := hP_int a (P.getVert_mem_support 1) (G.ne_of_adj hau).symm (G.ne_of_adj haw)
        obtain ⟨wa, hwa⟩ := ha_int.1.exists_walk_length_eq_dist
        have hle := G.dist_le (wa.concat hau.symm)
        simp only [Walk.length_concat, hwa, hu.2] at hle
        exact ⟨a, ⟨ha_int.1, by omega⟩, hau.symm, haw⟩
    obtain ⟨a, haS, ha1, ha3⟩ := hcommon_prev (hx_odd 1 (by decide)) (hx_odd 3 (by decide))
      (fun h ↦ by have := hx_inj h; revert this; decide) (hx_even 2 (by decide))
      ((hx_adj 1 2).mpr (by decide)) ((hx_adj 3 2).mpr (by decide))
    obtain ⟨b, hbS, hb7, hb9⟩ := hcommon_prev (hx_odd 7 (by decide)) (hx_odd 9 (by decide))
      (fun h ↦ by have := hx_inj h; revert this; decide) (hx_even 8 (by decide))
      ((hx_adj 7 8).mpr (by decide)) ((hx_adj 9 8).mpr (by decide))
    let A : Set V := {z | G.Reachable v₀ z ∧ G.dist v₀ z % 2 = (d₀ + 1) % 2}
    let B : Set V := {z | G.Reachable v₀ z ∧ G.dist v₀ z % 2 = d₀ % 2}
    have hA_ind : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w :=
      fun u hu w hw ↦ not_adj_of_reachable_dist_mod_eq hcb.isBipartite hu.1 hw.1
        (hu.2.trans hw.2.symm)
    have hB_ind : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w :=
      fun u hu w hw ↦ not_adj_of_reachable_dist_mod_eq hcb.isBipartite hu.1 hw.1
        (hu.2.trans hw.2.symm)
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ hzA hzB ↦ by
      have := hzA.2.symm.trans hzB.2; omega
    have hmemA_prev : ∀ {z : V}, z ∈ S (d₀ - 1) → z ∈ A :=
      fun ⟨hr, hd⟩ ↦ ⟨hr, by rw [hd]; omega⟩
    have hmemA_even : ∀ i : Fin 12, Even i.val → x i ∈ A :=
      fun i hi ↦ let ⟨hr, hd⟩ := hx_even i hi; ⟨hr, by rw [hd]⟩
    have hmemB_odd : ∀ i : Fin 12, Odd i.val → x i ∈ B :=
      fun i hi ↦ let ⟨hr, hd⟩ := hx_odd i hi; ⟨hr, by rw [hd]⟩
    have hprev_ne_x : ∀ {z : V}, z ∈ S (d₀ - 1) → ∀ i : Fin 12, z ≠ x i := by
      intro z hz i heq; dsimp [x] at heq
      rcases (f i).2.2 with hd | hd <;> (subst heq; have := hz.2; omega)
    have hnadj_prev_even : ∀ {z : V}, z ∈ S (d₀ - 1) → ∀ i : Fin 12, Even i.val →
        ¬ G.Adj z (x i) := fun hz i hi hadj ↦ by
      obtain ⟨wz, hwz⟩ := hz.1.exists_walk_length_eq_dist
      have hle := G.dist_le (wz.concat hadj)
      simp only [Walk.length_concat, hwz, hz.2, (hx_even i hi).2] at hle; omega
    have hne_idx : ∀ {i j : Fin 12}, i ≠ j → x i ≠ x j := fun hne heq ↦ hne (hx_inj heq)
    have hnb1 : ¬ G.Adj b (x 1) := fun hb1 ↦
      not_isInducedSubgraphFree_graphX_of_bipartite hA_ind hB_ind hAB_disj
        (hmemA_even 8 (by decide)) (hmemA_prev hbS) (hmemA_even 0 (by decide))
        (hmemA_even 2 (by decide)) (hmemB_odd 7 (by decide)) (hmemB_odd 9 (by decide))
        (hmemB_odd 1 (by decide)) (hprev_ne_x hbS 8).symm (hne_idx (by decide))
        (hne_idx (by decide)) (hprev_ne_x hbS 0) (hprev_ne_x hbS 2) (hne_idx (by decide))
        (hne_idx (by decide)) (hne_idx (by decide)) (hne_idx (by decide))
        ((hx_adj 8 7).mpr (by decide)) hb7.symm hb9 ((hx_adj 9 8).mpr (by decide)) hb1
        ((hx_adj 1 0).mpr (by decide)) ((hx_adj 1 2).mpr (by decide))
        (mt (hx_adj 8 1).mp (by decide)) (mt (hx_adj 0 7).mp (by decide))
        (mt (hx_adj 0 9).mp (by decide)) (mt (hx_adj 2 7).mp (by decide))
        (mt (hx_adj 2 9).mp (by decide)) hX
    have hnb3 : ¬ G.Adj b (x 3) := fun hb3 ↦
      not_isInducedSubgraphFree_graphX_of_bipartite hA_ind hB_ind hAB_disj
        (hmemA_even 8 (by decide)) (hmemA_prev hbS) (hmemA_even 2 (by decide))
        (hmemA_even 4 (by decide)) (hmemB_odd 7 (by decide)) (hmemB_odd 9 (by decide))
        (hmemB_odd 3 (by decide)) (hprev_ne_x hbS 8).symm (hne_idx (by decide))
        (hne_idx (by decide)) (hprev_ne_x hbS 2) (hprev_ne_x hbS 4) (hne_idx (by decide))
        (hne_idx (by decide)) (hne_idx (by decide)) (hne_idx (by decide))
        ((hx_adj 8 7).mpr (by decide)) hb7.symm hb9 ((hx_adj 9 8).mpr (by decide)) hb3
        ((hx_adj 3 2).mpr (by decide)) ((hx_adj 3 4).mpr (by decide))
        (mt (hx_adj 8 3).mp (by decide)) (mt (hx_adj 2 7).mp (by decide))
        (mt (hx_adj 2 9).mp (by decide)) (mt (hx_adj 4 7).mp (by decide))
        (mt (hx_adj 4 9).mp (by decide)) hX
    have hna7 : ¬ G.Adj a (x 7) := fun ha7 ↦
      not_isInducedSubgraphFree_graphX_of_bipartite hA_ind hB_ind hAB_disj
        (hmemA_even 2 (by decide)) (hmemA_prev haS) (hmemA_even 6 (by decide))
        (hmemA_even 8 (by decide)) (hmemB_odd 1 (by decide)) (hmemB_odd 3 (by decide))
        (hmemB_odd 7 (by decide)) (hprev_ne_x haS 2).symm (hne_idx (by decide))
        (hne_idx (by decide)) (hprev_ne_x haS 6) (hprev_ne_x haS 8) (hne_idx (by decide))
        (hne_idx (by decide)) (hne_idx (by decide)) (hne_idx (by decide))
        ((hx_adj 2 1).mpr (by decide)) ha1.symm ha3 ((hx_adj 3 2).mpr (by decide)) ha7
        ((hx_adj 7 6).mpr (by decide)) ((hx_adj 7 8).mpr (by decide))
        (mt (hx_adj 2 7).mp (by decide)) (mt (hx_adj 6 1).mp (by decide))
        (mt (hx_adj 6 3).mp (by decide)) (mt (hx_adj 8 1).mp (by decide))
        (mt (hx_adj 8 3).mp (by decide)) hX
    have hab_ne : a ≠ b := fun heq ↦ hnb3 (heq ▸ ha3)
    have hab_nadj : ¬ G.Adj a b := hA_ind a (hmemA_prev haS) b (hmemA_prev hbS)
    have hd₀_ge2 : 2 ≤ d₀ := by
      by_contra hlt
      obtain ⟨wa, hwa⟩ := haS.1.exists_walk_length_eq_dist
      obtain ⟨wb, hwb⟩ := hbS.1.exists_walk_length_eq_dist
      exact hab_ne ((Walk.eq_of_length_eq_zero (hwa.trans (by have := haS.2; omega))).symm.trans
        (Walk.eq_of_length_eq_zero (hwb.trans (by have := hbS.2; omega))))
    obtain ⟨pa, hpa_adj, hpa_d⟩ := exists_adj_dist_pred_of_reachable_ne haS.1
      (fun heq ↦ by subst heq; simp [S] at haS; omega)
    obtain ⟨pb, hpb_adj, hpb_d⟩ := exists_adj_dist_pred_of_reachable_ne hbS.1
      (fun heq ↦ by subst heq; simp [S] at hbS; omega)
    obtain ⟨Pab, hPab_path, hPab_cl, hPab_len2, hPab_int⟩ :=
      exists_chordless_path_through_ball v₀ (d₀ - 2) hab_ne hab_nadj
        ⟨pa, haS.1.trans hpa_adj.symm.reachable, by rw [haS.2] at hpa_d; omega, hpa_adj⟩
        ⟨pb, hbS.1.trans hpb_adj.symm.reachable, by rw [hbS.2] at hpb_d; omega, hpb_adj⟩
    have hint_no_x : ∀ z ∈ Pab.support, z ≠ a → z ≠ b → ∀ i : Fin 12,
        z ≠ x i ∧ ¬ G.Adj z (x i) := fun z hz hza hzb i ↦ by
      obtain ⟨hzr, hzd⟩ := hPab_int z hz hza hzb
      have hxi_ge : d₀ ≤ G.dist v₀ (x i) := by dsimp [x]; rcases (f i).2.2 with h | h <;> omega
      refine ⟨fun heq ↦ by subst heq; omega, fun hadj ↦ ?_⟩
      obtain ⟨wz, hwz⟩ := hzr.exists_walk_length_eq_dist
      have hle := G.dist_le (wz.concat hadj)
      simp only [Walk.length_concat, hwz] at hle; omega
    have bridge_contradiction : ∀ (s m : ℕ) (hs : s + m < 12), 2 ≤ m →
        (∀ k : ℕ, (hk : k ≤ m) → (G.Adj a (x ⟨s + k, by omega⟩) ↔ k = 0)) →
        (∀ k : ℕ, (hk : k ≤ m) → (G.Adj b (x ⟨s + k, by omega⟩) ↔ k = m)) → False := by
      intro s m hs hm2 ha_iff hb_iff
      let gFun : Fin (m + 3) → V := fun j ↦
        if j.val = 0 then a
        else if hj : j.val ≤ m + 1 then x ⟨s + (j.val - 1), by omega⟩
        else b
      have hg_inj : Function.Injective gFun := fun j₁ j₂ heq ↦ by
        dsimp only [gFun] at heq
        split_ifs at heq with h10 h1m h20 h2m h20' h2m' h20'' h2m''
        · exact Fin.ext (by omega)
        · exact (hprev_ne_x haS _ heq).elim
        · exact (hab_ne heq).elim
        · exact (hprev_ne_x haS _ heq.symm).elim
        · have := congrArg Fin.val (hx_inj heq); dsimp at this; exact Fin.ext (by omega)
        · exact (hprev_ne_x hbS _ heq.symm).elim
        · exact (hab_ne heq.symm).elim
        · exact (hprev_ne_x hbS _ heq).elim
        · exact Fin.ext (by omega)
      have hg_adj : ∀ {j₁ j₂ : Fin (m + 3)},
          G.Adj (gFun j₁) (gFun j₂) ↔ (pathGraph (m + 3)).Adj j₁ j₂ := by
        have step_aux : ∀ {u' v' : Fin (m + 3)}, u'.val ≤ v'.val →
            (G.Adj (gFun u') (gFun v') ↔ u'.val + 1 = v'.val) := fun {u' v'} huv ↦ by
          dsimp only [gFun]
          split_ifs with hu0 hum hv0 hvm hv0' hvm' hv0'' hvm''
          · exact iff_of_false (G.loopless.irrefl a) (by omega)
          · rw [ha_iff (v'.val - 1) (by omega)]; omega
          · exact iff_of_false hab_nadj (by omega)
          · omega
          · rw [hx_adj, pathGraph_adj]; dsimp; omega
          · rw [G.adj_comm, hb_iff (u'.val - 1) (by omega)]; omega
          · omega
          · omega
          · exact iff_of_false (G.loopless.irrefl b) (by omega)
        intro j₁ j₂
        rcases le_total j₁.val j₂.val with hle | hge
        · rw [step_aux hle, pathGraph_adj]; omega
        · rw [G.adj_comm, step_aux hge, pathGraph_adj]; omega
      obtain ⟨Q, hQ_path, hQ_cl, hQ_len, hQ_supp⟩ :=
        exists_chordless_walk_of_pathGraph_embedding (m := m + 2) ⟨⟨gFun, hg_inj⟩, hg_adj⟩
      have hQ0 : gFun ⟨0, by omega⟩ = a := by simp [gFun]
      have hQm : gFun ⟨m + 2, by omega⟩ = b := by simp [gFun]
      let Q' : G.Walk a b := Q.copy hQ0 hQm
      have hQ'_path : Q'.IsPath := (Walk.isPath_copy _ _ _).mpr hQ_path
      have hQ'_cl : Q'.IsChordless := by
        rw [Walk.isChordless_iff_forall_mem_edges]
        intro u' v' hu' hv' hadj
        rw [Walk.support_copy] at hu' hv'; rw [Walk.edges_copy]
        exact hQ_cl.mem_edges hu' hv' hadj
      refine not_isChordalBipartite_of_two_chordless_paths hcb hab_ne hab_nadj hPab_path hPab_cl
        hQ'_path hQ'_cl (by rw [Walk.length_copy Q hQ0 hQm, hQ_len]; omega)
        fun z hz hza hzb t ht hta htb ↦ ?_
      have ht' : t ∈ Q.support := by rwa [Walk.support_copy] at ht
      obtain ⟨j, rfl⟩ := hQ_supp t ht'
      change _ ≠ gFun j ∧ ¬ G.Adj _ (gFun j)
      by_cases hj0 : j.val = 0
      · have hj0' : j = 0 := Fin.ext hj0
        exact (hta (by simp [gFun, hj0'])).elim
      · have hj0' : j ≠ 0 := fun h ↦ hj0 (congrArg Fin.val h)
        by_cases hjm : j.val ≤ m + 1
        · simpa [gFun, hj0', hjm] using hint_no_x z hz hza hzb ⟨s + (j.val - 1), by omega⟩
        · exact (htb (by simp [gFun, hj0', hjm])).elim
    have ha5 : G.Adj a (x 5) := by
      by_contra hna5
      by_cases hb5 : G.Adj b (x 5)
      · exact bridge_contradiction 3 2 (by omega) (by omega)
          (fun k hk ↦ by
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
            · exact iff_of_true ha3 rfl
            · exact iff_of_false (hnadj_prev_even haS 4 (by decide)) (by omega)
            · exact iff_of_false hna5 (by omega))
          (fun k hk ↦ by
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
            · exact iff_of_false hnb3 (by omega)
            · exact iff_of_false (hnadj_prev_even hbS 4 (by decide)) (by omega)
            · exact iff_of_true hb5 rfl)
      · exact bridge_contradiction 3 4 (by omega) (by omega)
          (fun k hk ↦ by
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
              rfl | rfl | rfl | rfl | rfl
            · exact iff_of_true ha3 rfl
            · exact iff_of_false (hnadj_prev_even haS 4 (by decide)) (by omega)
            · exact iff_of_false hna5 (by omega)
            · exact iff_of_false (hnadj_prev_even haS 6 (by decide)) (by omega)
            · exact iff_of_false hna7 (by omega))
          (fun k hk ↦ by
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
              rfl | rfl | rfl | rfl | rfl
            · exact iff_of_false hnb3 (by omega)
            · exact iff_of_false (hnadj_prev_even hbS 4 (by decide)) (by omega)
            · exact iff_of_false hb5 (by omega)
            · exact iff_of_false (hnadj_prev_even hbS 6 (by decide)) (by omega)
            · exact iff_of_true hb7 rfl)
    have hb5 : G.Adj b (x 5) := by
      by_contra hnb5
      exact bridge_contradiction 5 2 (by omega) (by omega)
        (fun k hk ↦ by
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
          · exact iff_of_true ha5 rfl
          · exact iff_of_false (hnadj_prev_even haS 6 (by decide)) (by omega)
          · exact iff_of_false hna7 (by omega))
        (fun k hk ↦ by
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
          · exact iff_of_false hnb5 (by omega)
          · exact iff_of_false (hnadj_prev_even hbS 6 (by decide)) (by omega)
          · exact iff_of_true hb7 rfl)
    exact not_isInducedSubgraphFree_graphX_of_bipartite hA_ind hB_ind hAB_disj
      (hmemA_even 2 (by decide)) (hmemA_prev haS) (hmemA_prev hbS) (hmemA_even 6 (by decide))
      (hmemB_odd 1 (by decide)) (hmemB_odd 3 (by decide)) (hmemB_odd 5 (by decide))
      (hprev_ne_x haS 2).symm (hprev_ne_x hbS 2).symm (hne_idx (by decide))
      hab_ne (hprev_ne_x haS 6) (hprev_ne_x hbS 6)
      (hne_idx (by decide)) (hne_idx (by decide)) (hne_idx (by decide))
      ((hx_adj 2 1).mpr (by decide)) ha1.symm ha3 ((hx_adj 3 2).mpr (by decide))
      ha5 hb5.symm ((hx_adj 5 6).mpr (by decide))
      (mt (hx_adj 2 5).mp (by decide)) hnb1 hnb3
      (mt (hx_adj 6 1).mp (by decide)) (mt (hx_adj 6 3).mp (by decide)) hX

/-- **Factoriality of $X$-free chordal bipartite graphs**: the class of $X$-free chordal
bipartite graphs is a factorial graph class. -/
theorem thm_X :
    IsFactorialGraphClass (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree graphX) := by
  classical
  rw [isFactorialGraphClass_iff]
  refine ⟨?_, hasAtLeastFactorialSpeed_chainGraphClass.mono fun _ _ hG ↦
    ⟨IsChainGraph.isChordalBipartite hG, IsChainGraph.isInducedSubgraphFree_graphX hG⟩⟩
  refine hasAtMostFactorialSpeed_of_locallyBoundedCovering
    (isHereditaryGraphClass_chordalBipartite_isInducedSubgraphFree (pathGraph 12)).isGraphClass
    (hasAtMostFactorialSpeed_pathFreeChordalBipartite 12) 2 fun n G ⟨hcb, hX⟩ ↦ ?_
  let r : G.ConnectedComponent → Fin n := fun C ↦ C.nonempty_supp.some
  have hr_comp : ∀ C : G.ConnectedComponent, G.connectedComponentMk (r C) = C :=
    fun C ↦ (C.mem_supp_iff (r C)).mp C.nonempty_supp.some_mem
  let ι := G.ConnectedComponent × Fin (n + 1)
  let V_i : ι → Set (Fin n) := fun p ↦
    {u : Fin n | G.Reachable (r p.1) u ∧ (G.dist (r p.1) u = p.2.val ∨
      G.dist (r p.1) u = p.2.val + 1)}
  have hdist_le_n : ∀ {v u : Fin n}, G.Reachable v u → G.dist v u ≤ n := fun hr ↦ by
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    have h1 := Walk.length_bypass_le_length w
    have h2 := G.dist_le w.bypass
    have h3 := (Walk.bypass_isPath w).support_nodup.length_le_card
    rw [Walk.length_support, Fintype.card_fin] at h3; omega
  refine ⟨ι, inferInstance, V_i, fun i ↦ G.induce (V_i i), ?_, fun i ↦
    ⟨hcb.induce (V_i i), isInducedSubgraphFree_path12_bfs_layers hcb hX (r i.1) i.2.val⟩⟩
  rw [isLocallyBoundedCovering_def, isGraphCovering_def, isVertexBoundedFamily_iff_of_finite]
  refine ⟨⟨?_, fun u v ↦ ?_⟩, fun u ↦ ?_⟩
  · ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let C := G.connectedComponentMk u
    have hru : G.Reachable (r C) u := ConnectedComponent.exact (hr_comp C)
    exact ⟨(C, ⟨G.dist (r C) u, by have := hdist_le_n hru; omega⟩), hru, Or.inl rfl⟩
  · refine ⟨fun hadj ↦ ?_, fun ⟨_, _, _, hadj⟩ ↦ hadj⟩
    let C := G.connectedComponentMk u
    have hru : G.Reachable (r C) u := ConnectedComponent.exact (hr_comp C)
    have hrv : G.Reachable (r C) v := hru.trans hadj.reachable
    obtain ⟨wu, hwu⟩ := hru.exists_walk_length_eq_dist
    obtain ⟨wv, hwv⟩ := hrv.exists_walk_length_eq_dist
    have hle1 : G.dist (r C) v ≤ G.dist (r C) u + 1 :=
      (G.dist_le (wu.concat hadj)).trans (by simp [hwu])
    have hle2 : G.dist (r C) u ≤ G.dist (r C) v + 1 :=
      (G.dist_le (wv.concat hadj.symm)).trans (by simp [hwv])
    let m := min (G.dist (r C) u) (G.dist (r C) v)
    exact ⟨(C, ⟨m, by have := hdist_le_n hru; dsimp [m]; omega⟩),
      ⟨hru, by dsimp [m]; omega⟩, ⟨hrv, by dsimp [m]; omega⟩, hadj⟩
  · let C₀ := G.connectedComponentMk u
    have hru : G.Reachable (r C₀) u := ConnectedComponent.exact (hr_comp C₀)
    let d := G.dist (r C₀) u
    have hd_lt : d < n + 1 := by have := hdist_le_n hru; omega
    let p₁ : ι := (C₀, ⟨d, hd_lt⟩)
    let p₂ : ι := (C₀, ⟨d - 1, by omega⟩)
    have hsub : {i : ι | u ∈ V_i i} ⊆ ({p₁, p₂} : Set ι) := by
      rintro ⟨C, j⟩ ⟨hrC, hj⟩
      have hC : C = C₀ := (hr_comp C).symm.trans (ConnectedComponent.sound hrC)
      subst hC
      rcases hj with hj1 | hj2
      · exact Or.inl (Prod.ext rfl (Fin.ext hj1.symm))
      · refine Or.inr (Prod.ext rfl (Fin.ext ?_))
        change j.val = d - 1; dsimp [d] at hj2 ⊢; omega
    exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le p₁ {p₂}).trans (by simp))

end TheoremX

end Papers.arxiv_2303_04453
