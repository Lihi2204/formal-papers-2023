module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kanel-Belov, Rodion Zaytsev,
   "Insolvability of $x^x = a$ in elementary functions", arXiv:2312.02174 (v1),
   https://arxiv.org/abs/2312.02174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02174.KhovanskiiTheorem
public import Papers.arxiv_2312_02174.Monodromy
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Topology.Homotopy.Monodromy.BasepointChange

/-!
# Section 4 (Part 3): Non-Solvability and Semantic Insolvability in Elementary Functions

This module completes the formalization of Alexey Kanel-Belov and Rodion Zaytsev,
*"Insolvability of $x^x = a$ in elementary functions"* (`arXiv:2312.02174v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-Solvability of `Equiv.Perm RootFiber` and Transitive Transposition Subgroups
   (`solvability.tex:120–123`)**:
   - `not_isSolvable_perm_rootFiber`, `not_isSolvable_of_rootTransposition_mem`, and
     `not_isSolvable_transpositionSubgroup_of_isPretransitive`.
2. **Semantic Insolvability of $z + e^z = w$ (`solvability.tex:53–56, 118–125`)**:
   - `not_exists_elementaryGermAt_expAddMap_eq` and `not_exists_elementaryOn_expAddMap_eq`:
     combining Khovanskii's iterated-commutator fixation theorem (`KhovanskiiTheorem`) with
     non-trivial covering monodromy (`Monodromy`), no elementary germ can locally invert
     $f(z) = z + e^z$ on any neighborhood of a regular value or any nonempty open set.
3. **Semantic Insolvability of $x^x = a$ (`solvability.tex:59–67, 123–124`)**:
   - `not_exists_elementaryGermAt_exp_log_mul_self`, `not_exists_elementaryGermAt_cpow_self`,
     `not_exists_elementaryOn_cpow_self`, and `not_exists_elementaryOn_real_rpow_self`:
     using the double-exponential/double-logarithm reduction from Section 2.1, neither complex
     $x^x = a$ nor real $x^x = a$ ($a > 1$) admits a local elementary analytic solution.
4. **Non-Vacuity Witnesses**:
   - `exists_analyticAt_expAddMap_eq_zero`, `exists_analyticAt_cpow_self_eq`, and
     `exists_isElementaryGermAt_transforms` exhibit genuine holomorphic inverse branches and
     elementary transforms confirming the hypotheses are non-vacuous.
-/

public section

namespace Papers.arxiv_2312_02174

open Complex Filter Metric Set Topology
open scoped unitInterval

/-! ### 1. Non-Solvability of `Equiv.Perm RootFiber` and Transitive Subgroups -/

/-- The full permutation group $\mathrm{Equiv.Perm}\ \mathrm{RootFiber}$ on the root fiber is not
solvable (`solvability.tex:123`). -/
theorem not_isSolvable_perm_rootFiber : ¬ Group.IsSolvable (Equiv.Perm RootFiber) :=
  Equiv.Perm.not_isSolvable RootFiber five_le_card_rootFiber

private noncomputable def fin5ToRootFiber : Fin 5 ↪ RootFiber :=
  ⟨fun i => stripRoot i.val, fun _ _ h => Fin.ext (stripRoot_injective h)⟩

private theorem viaEmbeddingHom_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (i j : α) :
    Equiv.Perm.viaEmbeddingHom ι (Equiv.swap i j) = Equiv.swap (ι i) (ι j) := by
  ext x
  rw [Equiv.Perm.viaEmbeddingHom_apply]
  by_cases hx : x ∈ Set.range ι
  · rcases hx with ⟨k, rfl⟩
    rw [Equiv.Perm.viaEmbedding_apply, ι.injective.swap_apply]
  · rw [(Equiv.swap i j).viaEmbedding_apply_of_notMem ι x hx]
    have hxi : x ≠ ι i := fun h => hx ⟨i, h.symm⟩
    have hxj : x ≠ ι j := fun h => hx ⟨j, h.symm⟩
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

private theorem swap_mem_of_rootTransposition_mem' [DecidableEq RootFiber]
    {G : Subgroup (Equiv.Perm RootFiber)}
    (hG : ∀ r : RootFiber, rootTransposition r ∈ G)
    (u v : RootFiber) : Equiv.swap u v ∈ G := by
  convert swap_mem_of_rootTransposition_mem hG u v

/-- Any subgroup $G \le \mathrm{Equiv.Perm}\ \mathrm{RootFiber}$ containing all simple-loop
transpositions $(1\, r)$ with the real root contains an embedded copy of $S_5$ and is therefore
not solvable (`solvability.tex:123`). -/
theorem not_isSolvable_of_rootTransposition_mem
    {G : Subgroup (Equiv.Perm RootFiber)}
    (hG : ∀ r : RootFiber, rootTransposition r ∈ G) :
    ¬ Group.IsSolvable G := by
  classical
  intro hsolv
  have hle : (⊤ : Subgroup (Equiv.Perm (Fin 5))) ≤
      G.comap (Equiv.Perm.viaEmbeddingHom fin5ToRootFiber) := by
    rw [← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro _ ⟨i, j, _, rfl⟩
    change Equiv.Perm.viaEmbeddingHom fin5ToRootFiber (Equiv.swap i j) ∈ G
    rw [viaEmbeddingHom_swap]
    exact swap_mem_of_rootTransposition_mem' hG (fin5ToRootFiber i) (fin5ToRootFiber j)
  let φ : Equiv.Perm (Fin 5) →* G :=
    (Equiv.Perm.viaEmbeddingHom fin5ToRootFiber).codRestrict G
      (fun τ => hle (Subgroup.mem_top τ))
  have hφ_inj : Function.Injective φ := fun τ₁ τ₂ h =>
    Equiv.Perm.viaEmbeddingHom_injective fin5ToRootFiber (congrArg Subtype.val h)
  exact Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_isSolvable_injective hφ_inj)

/-- Any transitive simple-loop transposition subgroup on `RootFiber` is not solvable
(`solvability.tex:121–123`). -/
theorem not_isSolvable_transpositionSubgroup_of_isPretransitive {S : Set RootFiber}
    (htrans : MulAction.IsPretransitive (transpositionSubgroup S) RootFiber) :
    ¬ Group.IsSolvable (transpositionSubgroup S) :=
  not_isSolvable_of_rootTransposition_mem (rootTransposition_mem_of_isPretransitive htrans)

/-! ### 2. Iterated Commutator Non-Triviality for `evalLoopWordIn` and `iterCommWord` -/

private def evalGroupWordRev {G : Type*} [Group G] {N : ℕ} (g : Fin N → G) :
    LoopWord N → G
  | [] => 1
  | (i, true) :: w => evalGroupWordRev g w * g i
  | (i, false) :: w => evalGroupWordRev g w * (g i)⁻¹

private theorem evalGroupWordRev_append {G : Type*} [Group G] {N : ℕ} (g : Fin N → G)
    (u v : LoopWord N) :
    evalGroupWordRev g (u ++ v) = evalGroupWordRev g v * evalGroupWordRev g u := by
  induction u with
  | nil => simp [evalGroupWordRev]
  | cons p u ih =>
      rcases p with ⟨i, _ | _⟩ <;> simp [evalGroupWordRev, ih, mul_assoc]

private theorem evalGroupWordRev_invLoopWord {G : Type*} [Group G] {N : ℕ} (g : Fin N → G)
    (w : LoopWord N) :
    evalGroupWordRev g (invLoopWord w) = (evalGroupWordRev g w)⁻¹ := by
  induction w with
  | nil => simp [invLoopWord_def, evalGroupWordRev]
  | cons p w ih =>
      have h1 : invLoopWord (p :: w) = invLoopWord w ++ [(p.1, !p.2)] := by
        simp [invLoopWord_def]
      rw [h1, evalGroupWordRev_append, ih]
      rcases p with ⟨i, _ | _⟩ <;> simp [evalGroupWordRev, mul_inv_rev]

private theorem evalGroupWordRev_commLoopWord {G : Type*} [Group G] {N : ℕ} (g : Fin N → G)
    (u v : LoopWord N) :
    evalGroupWordRev g (commLoopWord u v) =
      (evalGroupWordRev g v)⁻¹ * (evalGroupWordRev g u)⁻¹ *
        evalGroupWordRev g v * evalGroupWordRev g u := by
  rw [commLoopWord_def, evalGroupWordRev_append, evalGroupWordRev_append,
    evalGroupWordRev_append, evalGroupWordRev_invLoopWord, evalGroupWordRev_invLoopWord]
  group

private theorem evalGroupWordRev_map {G : Type*} [Group G] {M N : ℕ}
    (g : Fin N → G) (f : Fin M → Fin N) (w : LoopWord M) :
    evalGroupWordRev g (w.map fun p => (f p.1, p.2)) = evalGroupWordRev (g ∘ f) w := by
  induction w with
  | nil => simp [evalGroupWordRev]
  | cons p w ih =>
      rcases p with ⟨i, _ | _⟩ <;> simp [evalGroupWordRev, ih]

private theorem map_evalGroupWordRev {G H : Type*} [Group G] [Group H] (φ : G →* H)
    {N : ℕ} (g : Fin N → G) (w : LoopWord N) :
    φ (evalGroupWordRev g w) = evalGroupWordRev (fun i => φ (g i)) w := by
  induction w with
  | nil => simp [evalGroupWordRev]
  | cons p w ih =>
      rcases p with ⟨i, _ | _⟩ <;> simp [evalGroupWordRev, ih]

private theorem threeCycle_apply_left {α : Type*} [DecidableEq α]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) a = b := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]

private theorem threeCycle_apply_mid {α : Type*} [DecidableEq α]
    {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) b = c := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private theorem threeCycle_apply_right {α : Type*} [DecidableEq α] {a b c : α} :
    (Equiv.swap a b * Equiv.swap b c) c = a := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]

private theorem threeCycle_apply_of_ne {α : Type*} [DecidableEq α]
    {a b c x : α} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) x = x := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxb hxc,
    Equiv.swap_apply_of_ne_of_ne hxa hxb]

private theorem threeCycle_inv {α : Type*} [DecidableEq α] (a b c : α) :
    (Equiv.swap a b * Equiv.swap b c)⁻¹ = Equiv.swap c b * Equiv.swap b a := by
  simp only [mul_inv_rev, Equiv.Perm.inv_def, Equiv.symm_swap]
  rw [Equiv.swap_comm a b, Equiv.swap_comm b c]

private theorem threeCycle_commutator {α : Type*} [DecidableEq α]
    {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    (Equiv.swap a d * Equiv.swap d b)⁻¹ * (Equiv.swap a e * Equiv.swap e c)⁻¹ *
      (Equiv.swap a d * Equiv.swap d b) * (Equiv.swap a e * Equiv.swap e c) =
      Equiv.swap a b * Equiv.swap b c := by
  rw [threeCycle_inv a d b, threeCycle_inv a e c]
  ext x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases hxa : x = a
  · subst hxa
    rw [threeCycle_apply_left hae hac, threeCycle_apply_of_ne hae.symm hde.symm hbe.symm,
      threeCycle_apply_mid hac.symm hae.symm, threeCycle_apply_right,
      threeCycle_apply_left hab hac]
  · by_cases hxb : x = b
    · subst hxb
      rw [threeCycle_apply_of_ne hab.symm hbe hbc, threeCycle_apply_right,
        threeCycle_apply_right, threeCycle_apply_of_ne hbc.symm hcd hac.symm,
        threeCycle_apply_mid hac hbc]
    · by_cases hxc : x = c
      · subst hxc
        rw [threeCycle_apply_right, threeCycle_apply_left had hab,
          threeCycle_apply_of_ne hcd.symm hde had.symm,
          threeCycle_apply_mid hab.symm had.symm, threeCycle_apply_right]
      · by_cases hxd : x = d
        · subst hxd
          rw [threeCycle_apply_of_ne had.symm hde hcd.symm, threeCycle_apply_mid hab hbd.symm,
            threeCycle_apply_of_ne hbc hbe hab.symm, threeCycle_apply_left hbd hab.symm,
            threeCycle_apply_of_ne had.symm hbd.symm hcd.symm]
        · by_cases hxe : x = e
          · subst hxe
            rw [threeCycle_apply_mid hac hce.symm,
              threeCycle_apply_of_ne hac.symm hcd hbc.symm,
              threeCycle_apply_left hce hac.symm,
              threeCycle_apply_of_ne hbe.symm hde.symm hae.symm,
              threeCycle_apply_of_ne hae.symm hbe.symm hce.symm]
          · rw [threeCycle_apply_of_ne hxa hxe hxc, threeCycle_apply_of_ne hxa hxd hxb,
              threeCycle_apply_of_ne hxc hxe hxa, threeCycle_apply_of_ne hxb hxd hxa,
              threeCycle_apply_of_ne hxa hxb hxc]

private theorem swap_mem_rootMonodromyGroup' [DecidableEq RootFiber] (u v : RootFiber) :
    Equiv.swap u v ∈ rootMonodromyGroup := by
  convert swap_mem_rootMonodromyGroup u v

private theorem exists_perm_iterCommWord [DecidableEq RootFiber] :
    ∀ (d : ℕ) (a b c : RootFiber), a ≠ b → a ≠ c → b ≠ c →
      ∃ g : Fin (2 ^ d) → Equiv.Perm RootFiber,
        (∀ i, g i ∈ rootMonodromyGroup) ∧
        evalGroupWordRev g (iterCommWord d) = Equiv.swap a b * Equiv.swap b c := by
  intro d
  induction d with
  | zero =>
    intro a b c _ _ _
    exact ⟨fun _ => Equiv.swap a b * Equiv.swap b c,
      fun _ => Subgroup.mul_mem _ (swap_mem_rootMonodromyGroup' a b)
        (swap_mem_rootMonodromyGroup' b c),
      by simp [iterCommWord_zero, evalGroupWordRev]⟩
  | succ d ih =>
    intro a b c hab hac hbc
    obtain ⟨d_pt, hd_mem⟩ := Infinite.exists_notMem_finset ({a, b, c} : Finset RootFiber)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_mem
    rcases hd_mem with ⟨hda, hdb, hdc⟩
    obtain ⟨e_pt, he_mem⟩ := Infinite.exists_notMem_finset ({a, b, c, d_pt} : Finset RootFiber)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_mem
    rcases he_mem with ⟨hea, heb, hec, hed⟩
    obtain ⟨g₁, hg₁_mem, hg₁_eq⟩ := ih a e_pt c (Ne.symm hea) hac hec
    obtain ⟨g₂, hg₂_mem, hg₂_eq⟩ := ih a d_pt b (Ne.symm hda) hab hdb
    let g : Fin (2 ^ (d + 1)) → Equiv.Perm RootFiber := fun i =>
      if h : i.1 < 2 ^ d then g₁ ⟨i.1, h⟩
      else g₂ ⟨i.1 - 2 ^ d, by
        have hi : i.1 < 2 ^ d * 2 := by simpa [pow_succ] using i.2
        omega⟩
    have hcomp₁ : g ∘ leftShift = g₁ := by
      ext i x; dsimp only [Function.comp_apply, g]; split_ifs with h
      · rw [show (⟨(leftShift i).1, h⟩ : Fin (2 ^ d)) = i from Fin.ext (leftShift_val i)]
      · exact False.elim (h (by rw [leftShift_val]; exact i.2))
    have hcomp₂ : g ∘ rightShift = g₂ := by
      ext i x; dsimp only [Function.comp_apply, g]; split_ifs with h
      · exfalso; rw [rightShift_val] at h; omega
      · have hfin : (⟨(rightShift i).1 - 2 ^ d, by
            have hi : (rightShift i).1 < 2 ^ d * 2 := by
              simpa [pow_succ] using (rightShift i).2
            omega⟩ : Fin (2 ^ d)) = i := by
          refine Fin.ext ?_; dsimp only; rw [rightShift_val]; omega
        rw [hfin]
    refine ⟨g, fun i => by dsimp only [g]; split_ifs; exacts [hg₁_mem _, hg₂_mem _], ?_⟩
    rw [iterCommWord_succ, evalGroupWordRev_commLoopWord, evalGroupWordRev_map,
      evalGroupWordRev_map, hcomp₁, hcomp₂, hg₁_eq, hg₂_eq]
    exact threeCycle_commutator hab hac (Ne.symm hda) (Ne.symm hea) hbc (Ne.symm hdb)
      (Ne.symm heb) (Ne.symm hdc) (Ne.symm hec) (Ne.symm hed)

private theorem fromPath_evalLoopWordIn {X : Type*} [TopologicalSpace X] {x : X} {N : ℕ}
    (α : Fin N → Path x x) (w : LoopWord N) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (evalLoopWordIn α w)) =
      evalGroupWordRev
        (fun i => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α i))) w := by
  induction w with
  | nil => simp [evalLoopWordIn_nil, evalGroupWordRev]; rfl
  | cons p w ih =>
    rcases p with ⟨i, _ | _⟩
    · simp only [evalLoopWordIn_cons_false, evalGroupWordRev, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm]
      rw [← ih]; ext; simp [FundamentalGroup.mul_def, FundamentalGroup.inv_def]
    · simp only [evalLoopWordIn_cons_true, evalGroupWordRev, Path.Homotopic.Quotient.mk_trans]
      rw [← ih]; ext; simp [FundamentalGroup.mul_def]

private theorem exists_evalLoopWordIn_monodromy_ne {N : ℕ} (w : LoopWord N)
    (x : RegularDomain) (q : Path basePoint x) (z₀ : ↥(expAddMapCovering ⁻¹' {x}))
    (g : Fin N → Equiv.Perm RootFiber) (hg : ∀ i, g i ∈ rootMonodromyGroup)
    (hne : evalGroupWordRev g w
      (rootFiberEquiv ((TauCeti.coveringFiberEquiv isCoveringMap_expAddMapCovering
        (Path.Homotopic.Quotient.mk q)).symm z₀)) ≠
      rootFiberEquiv ((TauCeti.coveringFiberEquiv isCoveringMap_expAddMapCovering
        (Path.Homotopic.Quotient.mk q)).symm z₀)) :
    ∃ α : Fin N → Path x x,
      isCoveringMap_expAddMapCovering.monodromy
        (Path.Homotopic.Quotient.mk (evalLoopWordIn α w)) z₀ ≠ z₀ := by
  have hloop : ∀ i : Fin N, ∃ α₀ : Path basePoint basePoint,
      analyticMonodromyHom (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α₀)) = g i := by
    intro i
    rcases rootMonodromyGroup_def ▸ hg i with ⟨γ, hγ⟩
    exact ⟨Quotient.out γ.toPath, by
      have hq : Path.Homotopic.Quotient.mk (Quotient.out γ.toPath) = γ.toPath := Quotient.out_eq _
      rw [hq]; exact hγ⟩
  choose α₀ hα₀ using hloop
  let α : Fin N → Path x x := fun i => (q.symm.trans (α₀ i)).trans q
  refine ⟨α, ?_⟩
  let eQ := TauCeti.coveringFiberEquiv isCoveringMap_expAddMapCovering
    (Path.Homotopic.Quotient.mk q)
  let ψ : Equiv.Perm RootFiber ≃* Equiv.Perm (expAddMapCovering ⁻¹' {x}) :=
    Equiv.permCongrHom (rootFiberEquiv.symm.trans eQ)
  have hperm_i : ∀ i : Fin N,
      isCoveringMap_expAddMapCovering.monodromyPerm x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α i))) = ψ (g i) := by
    intro i
    have hconj : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α₀ i)) =
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α i))) := by
      ext
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
      dsimp only [α]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      set q' := Path.Homotopic.Quotient.mk q
      set a' := Path.Homotopic.Quotient.mk (α₀ i)
      rw [Path.Homotopic.Quotient.trans_assoc (q'.symm.trans a') q' q'.symm,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
        ← Path.Homotopic.Quotient.trans_assoc q' q'.symm a',
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    have hbase := isCoveringMap_expAddMapCovering.monodromyPerm_fundamentalGroupMulEquivOfPath_symm
      q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α i)))
    rw [← hconj] at hbase
    have hgi : isCoveringMap_expAddMapCovering.monodromyPerm basePoint
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α₀ i))) =
        rootFiberEquiv.symm.permCongr (g i) := by
      rw [← hα₀ i, analyticMonodromyHom_apply]; ext y; simp [Equiv.permCongr_apply]
    rw [hgi] at hbase
    have h1 : isCoveringMap_expAddMapCovering.monodromyPerm x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α i))) =
        eQ.permCongr (eQ.symm.permCongr
          (isCoveringMap_expAddMapCovering.monodromyPerm x
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α i))))) := by
      ext y; simp
    rw [h1, ← hbase]; ext y; simp [ψ, eQ, Equiv.permCongr_apply]
  have hmon_w :
      isCoveringMap_expAddMapCovering.monodromy
        (Path.Homotopic.Quotient.mk (evalLoopWordIn α w)) z₀ =
      ψ (evalGroupWordRev g w) z₀ := by
    change isCoveringMap_expAddMapCovering.monodromyPerm x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (evalLoopWordIn α w))) z₀ =
      ψ (evalGroupWordRev g w) z₀
    rw [fromPath_evalLoopWordIn, map_evalGroupWordRev, ← MulEquiv.coe_toMonoidHom ψ,
      map_evalGroupWordRev]
    simp only [MulEquiv.coe_toMonoidHom, hperm_i]
  rw [hmon_w]
  intro heq
  have hz₀ : z₀ = eQ (rootFiberEquiv.symm (rootFiberEquiv (eQ.symm z₀))) := by
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact hne (rootFiberEquiv.symm.injective (eQ.injective (heq.trans hz₀)))

private theorem exists_iterCommWordIn_monodromy_ne (d : ℕ) (x : RegularDomain)
    (z₀ : ↥(expAddMapCovering ⁻¹' {x})) :
    ∃ α : Fin (2 ^ d) → Path x x,
      isCoveringMap_expAddMapCovering.monodromy
        (Path.Homotopic.Quotient.mk (evalLoopWordIn α (iterCommWord d))) z₀ ≠ z₀ := by
  classical
  let q : Path basePoint x := PathConnectedSpace.somePath basePoint x
  let r₀ : RootFiber := rootFiberEquiv
    ((TauCeti.coveringFiberEquiv isCoveringMap_expAddMapCovering
      (Path.Homotopic.Quotient.mk q)).symm z₀)
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({r₀} : Finset RootFiber)
  simp only [Finset.mem_singleton] at hb
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({r₀, b} : Finset RootFiber)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  obtain ⟨g, hg, hperm⟩ := exists_perm_iterCommWord d r₀ b c (Ne.symm hb) (Ne.symm hc.1)
    (Ne.symm hc.2)
  refine exists_evalLoopWordIn_monodromy_ne (iterCommWord d) x q z₀ g hg ?_
  change evalGroupWordRev g (iterCommWord d) r₀ ≠ r₀
  rw [hperm, threeCycle_apply_left (Ne.symm hb) (Ne.symm hc.1)]
  exact hb

/-! ### 3. Main Insolvability of $z + e^z = w$ in Elementary Functions -/

private theorem mem_regularValues_of_re_ne_neg_one {w : ℂ} (hw : w.re ≠ -1) :
    w ∈ RegularValues := by
  rw [mem_regularValues_iff]
  intro n h
  apply hw
  rw [h, criticalValue_re]

private theorem mem_regularValues_of_im_eq_zero {w : ℂ} (hw : w.im = 0) :
    w ∈ RegularValues := by
  rw [mem_regularValues_iff]
  intro n h
  have him : w.im = critIm n := by simpa [criticalValue_im] using congrArg Complex.im h
  exact critIm_ne_zero n (him.symm.trans hw)

/-- **Main Insolvability Theorem for $z + e^z = w$ (Germ Form, `solvability.tex:53–56, 118–125`)**:
No elementary germ `g` at a regular value `w₀ ∈ RegularValues` can satisfy
`expAddMap (g w) = w` on a neighborhood of `w₀`. -/
theorem not_exists_elementaryGermAt_expAddMap_eq
    {w₀ : ℂ} (hw₀ : w₀ ∈ RegularValues) {g : ℂ → ℂ}
    (hg : IsElementaryGermAt w₀ g)
    (hsol : (fun w => expAddMap (g w)) =ᶠ[𝓝 w₀] id) : False := by
  rcases (isElementaryGermAt_def w₀ g).mp hg with ⟨e, he⟩
  set d := e.logDepth
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.eventually_nhds_iff.mp (hsol.and he.analyticAt.eventually_analyticAt)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp isOpen_regularValues w₀ hw₀
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hball_reg : Metric.ball w₀ r ⊆ RegularValues :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
  have hball_sol : ∀ w ∈ Metric.ball w₀ r, expAddMap (g w) = w := fun w hw =>
    (hball₁ (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hw))).1
  have hball_cont : ContinuousOn g (Metric.ball w₀ r) := fun w hw =>
    (hball₁
      (Metric.mem_ball.mp
        (Metric.ball_subset_ball (min_le_left _ _) hw))).2.continuousAt.continuousWithinAt
  let x₀ : RegularDomain := ⟨w₀, hw₀⟩
  let z₀ : RegularPreimage :=
    ⟨g w₀, by rw [Set.mem_preimage, hball_sol w₀ (Metric.mem_ball_self hr)]; exact hw₀⟩
  have hz₀ : z₀ ∈ expAddMapCovering ⁻¹' {x₀} := Set.mem_singleton_iff.mpr (Subtype.ext (by
    rw [expAddMapCovering_coe]; exact hball_sol w₀ (Metric.mem_ball_self hr)))
  obtain ⟨α_dom, hα_mon⟩ := exists_iterCommWordIn_monodromy_ne d x₀ ⟨z₀, hz₀⟩
  let α : Fin (2 ^ d) → Path w₀ w₀ := fun i => (α_dom i).map continuous_subtype_val
  have hα_reg : ∀ i t, α i t ∈ RegularValues := fun i t => (α_dom i t).2
  obtain ⟨a₀', ha₀'_ball, ha₀'_reg, p, α', hα'_reg, hp_ball, _, hhom, _, _, hfix⟩ :=
    he.exists_perturbation_continuesTo_self_ball isOpen_regularValues hw₀ hr hball_reg
      one_pos α hα_reg (4 ^ d)
  have hfix_word : ContinuesTo g g (evalLoopWord α' (iterCommWord d)) := by
    simpa only [subIterCommWord_id] using hfix d le_rfl le_rfl id
  let x₀' : RegularDomain := ⟨a₀', ha₀'_reg⟩
  let z₀' : RegularPreimage :=
    ⟨g a₀', by rw [Set.mem_preimage, hball_sol a₀' ha₀'_ball]; exact ha₀'_reg⟩
  have hz₀' : z₀' ∈ expAddMapCovering ⁻¹' {x₀'} := Set.mem_singleton_iff.mpr (Subtype.ext (by
    rw [expAddMapCovering_coe]; exact hball_sol a₀' ha₀'_ball))
  have hp_mon : isCoveringMap_expAddMapCovering.monodromy
      (Path.Homotopic.Quotient.mk p) ⟨z₀, hz₀⟩ = ⟨z₀', hz₀'⟩ := by
    have hp_mem : ∀ t : unitInterval, g (p t : ℂ) ∈ expAddMap ⁻¹' RegularValues := fun t => by
      rw [Set.mem_preimage, hball_sol (p t : ℂ) (hp_ball t)]; exact (p t).2
    let Γ_p : C(unitInterval, RegularPreimage) :=
      ⟨fun t => ⟨g (p t : ℂ), hp_mem t⟩,
        Continuous.subtype_mk
          (hball_cont.comp_continuous (continuous_subtype_val.comp p.continuous) hp_ball) hp_mem⟩
    have hmon := isCoveringMap_expAddMapCovering.monodromy_eq_apply_one
      (γ := p) (e := ⟨z₀, hz₀⟩) (Γ := Γ_p)
      (funext fun t => Subtype.ext (by
        dsimp only [Function.comp_apply]; rw [expAddMapCovering_coe]
        exact hball_sol (p t : ℂ) (hp_ball t)))
      (Subtype.ext (by change g (p 0 : ℂ) = g w₀; rw [p.source]))
    exact Subtype.ext (hmon.trans (Subtype.ext (by change g (p 1 : ℂ) = g a₀'; rw [p.target])))
  let α'_dom : Fin (2 ^ d) → Path x₀' x₀' := fun i => (α' i).codRestrict (hα'_reg i)
  have hhom' : ∀ i, Path.Homotopic (α'_dom i) (p.symm.trans ((α_dom i).trans p)) := fun i => by
    have hcod : (α i).codRestrict (hα_reg i) = α_dom i := by
      ext t; rw [Path.codRestrict_coe]; rfl
    rw [← hcod]; exact hhom i
  have hfg_eq := fundamentalGroup_fromPath_evalLoopWordIn hhom' (iterCommWord d)
  have h_not_fix :
      isCoveringMap_expAddMapCovering.monodromy
        (Path.Homotopic.Quotient.mk (evalLoopWordIn α'_dom (iterCommWord d))) ⟨z₀', hz₀'⟩ ≠
      ⟨z₀', hz₀'⟩ := by
    rw [← hp_mon]
    intro hfix_m
    have hright := (IsCoveringMap.monodromy_eq_self_iff_fundamentalGroupMulEquivOfPath_symm_apply
      isCoveringMap_expAddMapCovering p ⟨z₀, hz₀⟩
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (evalLoopWordIn α'_dom (iterCommWord d))))).mp hfix_m
    rw [hfg_eq, MulEquiv.symm_apply_apply] at hright
    exact hα_mon hright
  rcases (continuesTo_iff g g _).mp hfix_word with ⟨F, hF_cont, hF0, hF1⟩
  let γ : Path a₀' a₀' := evalLoopWord α' (iterCommWord d)
  let γ_dom : Path x₀' x₀' := γ.codRestrict (evalLoopWord_mem_of_mem ha₀'_reg hα'_reg _)
  have hγ_dom_eq : γ_dom = evalLoopWordIn α'_dom (iterCommWord d) :=
    codRestrict_evalLoopWord ha₀'_reg hα'_reg (iterCommWord d)
  have hlift_eq : ∀ t : unitInterval, expAddMap (F t (γ t)) = γ t := by
    let G : unitInterval → ℂ → ℂ := fun t z => expAddMap (F t z) - z
    have hG_cont : TauCeti.IsAnalyticContinuationAlong G γ Set.univ :=
      ((hF_cont.add (IsAnalyticContinuationAlong.exp hF_cont)).sub
        (TauCeti.IsAnalyticContinuationAlong.const γ.continuous.continuousOn
          fun _ _ => analyticAt_id)).congr
        fun t _ => Eventually.of_forall fun z => by simp [G, expAddMap_apply]
    have h0_cont : TauCeti.IsAnalyticContinuationAlong (fun _ _ => (0 : ℂ)) γ Set.univ :=
      TauCeti.IsAnalyticContinuationAlong.const γ.continuous.continuousOn
        fun _ _ => analyticAt_const
    have hG0 : G 0 =ᶠ[𝓝 (γ 0)] (fun _ => (0 : ℂ)) := by
      rw [γ.source]
      have hF0' : G 0 =ᶠ[𝓝 a₀'] (fun z => expAddMap (g z) - z) :=
        hF0.mono fun z hz => by simp [G, hz]
      exact hF0'.trans (by
        filter_upwards [Metric.isOpen_ball.mem_nhds ha₀'_ball] with z hz
        simp [hball_sol z hz])
    intro t
    have heq := (hG_cont.eventuallyEq h0_cont isPreconnected_univ
      (a := (0 : unitInterval)) (b := t) trivial trivial hG0).eq_of_nhds
    change expAddMap (F t (γ t)) - γ t = 0 at heq
    exact sub_eq_zero.mp heq
  have hF_lift_cont : Continuous (fun t : unitInterval => F t (γ t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hloc : ∀ᶠ u in 𝓝 t, F u =ᶠ[𝓝 (γ u)] F t := by
      simpa [nhdsWithin_univ] using hF_cont.locallyEq t trivial
    exact ((hF_cont.analyticAt t trivial).continuousAt.comp γ.continuous.continuousAt).congr
      (hloc.mono fun u hu => hu.eq_of_nhds.symm)
  have hΓ_mem : ∀ t : unitInterval, F t (γ t) ∈ expAddMap ⁻¹' RegularValues := fun t => by
    rw [Set.mem_preimage, hlift_eq t]
    exact evalLoopWord_mem_of_mem ha₀'_reg hα'_reg (iterCommWord d) t
  let Γ : C(unitInterval, RegularPreimage) :=
    ⟨fun t => ⟨F t (γ t), hΓ_mem t⟩, Continuous.subtype_mk hF_lift_cont hΓ_mem⟩
  have h_fix :
      isCoveringMap_expAddMapCovering.monodromy
        (Path.Homotopic.Quotient.mk (evalLoopWordIn α'_dom (iterCommWord d))) ⟨z₀', hz₀'⟩ =
      ⟨z₀', hz₀'⟩ := by
    rw [← hγ_dom_eq]
    have hmon := isCoveringMap_expAddMapCovering.monodromy_eq_apply_one
      (γ := γ_dom) (e := ⟨z₀', hz₀'⟩) (Γ := Γ)
      (funext fun t => Subtype.ext (by
        dsimp only [Function.comp_apply]; rw [expAddMapCovering_coe, Path.codRestrict_coe]
        change expAddMap (F t (γ t)) = γ t; exact hlift_eq t))
      (Subtype.ext (by change F 0 (γ 0) = g a₀'; rw [γ.source]; exact hF0.eq_of_nhds))
    exact Subtype.ext (hmon.trans (Subtype.ext (by
      change F 1 (γ 1) = g a₀'; rw [γ.target]; exact hF1.eq_of_nhds)))
  exact h_not_fix h_fix

/-- **Main Insolvability Theorem for $z + e^z = w$ (Open-Domain Form,
`solvability.tex:53–56, 118–125`)**:
No elementary germ `g` at a point `w₀ ∈ U` of an open set `U ⊆ ℂ` can satisfy
`expAddMap (g w) = w` for all `w ∈ U`. -/
theorem not_exists_elementaryOn_expAddMap_eq
    {U : Set ℂ} (hU : IsOpen U) {w₀ : ℂ} (hw₀ : w₀ ∈ U)
    {g : ℂ → ℂ} (hg : IsElementaryGermAt w₀ g)
    (hsol : ∀ w ∈ U, expAddMap (g w) = w) : False := by
  rcases (isElementaryGermAt_def w₀ g).mp hg with ⟨e, he⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp he.eventually_shift
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have ⟨w₁, hw₁_ball, hw₁_re⟩ : ∃ w₁ ∈ Metric.ball w₀ r, w₁.re ≠ -1 := by
    by_cases hre : w₀.re = -1
    · refine ⟨w₀ + ((r / 2 : ℝ) : ℂ), ?_, by simp [hre]; linarith⟩
      simp only [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      linarith
    · exact ⟨w₀, Metric.mem_ball_self hr, hre⟩
  refine not_exists_elementaryGermAt_expAddMap_eq (mem_regularValues_of_re_ne_neg_one hw₁_re)
    ((isElementaryGermAt_def w₁ g).mpr
      ⟨e, hball₂ (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hw₁_ball))⟩)
    (?_)
  filter_upwards [Metric.isOpen_ball.mem_nhds hw₁_ball] with w hw
  exact hsol w (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hw))

/-! ### 4. Semantic Insolvability of $x^x = a$ in Elementary Functions -/

private theorem analyticAt_complex_log {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log z :=
  DifferentiableOn.analyticOnNhd
    (fun _ hw => (Complex.differentiableAt_log hw).differentiableWithinAt)
    Complex.isOpen_slitPlane z hz

private theorem exists_analyticAt_log_of_ne_zero {g : ℂ → ℂ} {a₀ : ℂ}
    (hg : AnalyticAt ℂ g a₀) (hne : g a₀ ≠ 0) :
    ∃ ℓ : ℂ → ℂ, AnalyticAt ℂ ℓ a₀ ∧ (fun z => Complex.exp (ℓ z)) =ᶠ[𝓝 a₀] g := by
  let ℓ : ℂ → ℂ := fun z => Complex.log (g a₀) + Complex.log (g z / g a₀)
  have h1 : g a₀ / g a₀ ∈ Complex.slitPlane := by
    rw [div_self hne]
    exact Complex.one_mem_slitPlane
  have hdiv_ana : AnalyticAt ℂ (fun z => g z / g a₀) a₀ := hg.div analyticAt_const hne
  have hℓ_ana : AnalyticAt ℂ ℓ a₀ :=
    analyticAt_const.add (AnalyticAt.comp_of_eq (analyticAt_complex_log h1) hdiv_ana rfl)
  have hmem : ∀ᶠ z in 𝓝 a₀, g z / g a₀ ∈ Complex.slitPlane :=
    hdiv_ana.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds h1)
  refine ⟨ℓ, hℓ_ana, ?_⟩
  filter_upwards [hmem] with z hz
  have hz' : g z / g a₀ ≠ 0 := Complex.slitPlane_ne_zero hz
  dsimp only [ℓ]
  rw [Complex.exp_add, Complex.exp_log hne, Complex.exp_log hz', mul_div_cancel₀ _ hne]

private theorem exists_const_add_of_exp_eq_nhds {L₁ L₂ : ℂ → ℂ} {a : ℂ}
    (hL₁ : AnalyticAt ℂ L₁ a) (hL₂ : AnalyticAt ℂ L₂ a)
    (hexp : (fun z => Complex.exp (L₁ z)) =ᶠ[𝓝 a] (fun z => Complex.exp (L₂ z))) :
    ∃ c : ℂ, L₁ =ᶠ[𝓝 a] (fun z => L₂ z + c) ∧ Complex.exp c = 1 := by
  have hsub : AnalyticAt ℂ (fun z => L₁ z - L₂ z) a := hL₁.sub hL₂
  have hopen : ∀ᶠ z in 𝓝 a,
      AnalyticAt ℂ (fun w => L₁ w - L₂ w) z ∧ Complex.exp (L₁ z) = Complex.exp (L₂ z) :=
    hsub.eventually_analyticAt.and hexp
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hopen
  have hdiff : DifferentiableOn ℂ (fun z => L₁ z - L₂ z) (Metric.ball a r) :=
    fun z hz => (hball (Metric.mem_ball.mp hz)).1.differentiableAt.differentiableWithinAt
  have hderiv : ∀ z ∈ Metric.ball a r, deriv (fun w => L₁ w - L₂ w) z = 0 := by
    intro z hz
    have h1 : (fun w => Complex.exp (L₁ w - L₂ w)) =ᶠ[𝓝 z] (fun _ => (1 : ℂ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      rw [Complex.exp_sub, (hball (Metric.mem_ball.mp hw)).2, div_self (Complex.exp_ne_zero _)]
    have hd1 : HasDerivAt (fun w => Complex.exp (L₁ w - L₂ w)) 0 z :=
      (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq h1
    have hd2 : HasDerivAt (fun w => Complex.exp (L₁ w - L₂ w))
        (Complex.exp (L₁ z - L₂ z) * deriv (fun w => L₁ w - L₂ w) z) z :=
      ((hball (Metric.mem_ball.mp hz)).1.differentiableAt.hasDerivAt).cexp
    have hmul : Complex.exp (L₁ z - L₂ z) * deriv (fun w => L₁ w - L₂ w) z = 0 :=
      hd2.unique hd1
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.exp_ne_zero _)
  have hconst : ∀ z ∈ Metric.ball a r, L₁ z - L₂ z = L₁ a - L₂ a := fun z hz =>
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected hdiff hderiv hz
      (Metric.mem_ball_self hr)
  refine ⟨L₁ a - L₂ a, ?_, ?_⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
    have := hconst z hz
    linear_combination this
  · rw [Complex.exp_sub, (hball (Metric.mem_ball_self hr)).2, div_self (Complex.exp_ne_zero _)]

/-- **Semantic Insolvability of $x^x = a$ with Explicit Analytic Logarithm Branch
(`solvability.tex:59–67, 123–124`)**:
No elementary germ `g` together with an analytic logarithm branch `ℓ` (`exp ∘ ℓ =ᶠ g`) can
satisfy `exp (ℓ a * g a) = a` near `a₀`. -/
theorem not_exists_elementaryGermAt_exp_log_mul_self
    {a₀ : ℂ} {g ℓ : ℂ → ℂ} (hg : IsElementaryGermAt a₀ g)
    (hℓ_ana : AnalyticAt ℂ ℓ a₀)
    (hℓ_exp : (fun a => Complex.exp (ℓ a)) =ᶠ[𝓝 a₀] g)
    (hsol : (fun a => Complex.exp (ℓ a * g a)) =ᶠ[𝓝 a₀] id) : False := by
  rcases (isElementaryGermAt_def a₀ g).mp hg with ⟨e, he⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (he.eventually_shift.and (hℓ_ana.eventually_analyticAt.and
      (hℓ_exp.eventuallyEq_nhds.and hsol.eventuallyEq_nhds)))
  have ⟨a₁, ha₁_ball, ha₁_im⟩ : ∃ a₁ ∈ Metric.ball a₀ r, a₁.im ≠ 0 := by
    by_cases him : a₀.im = 0
    · refine ⟨a₀ + ((r / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
      · simp only [Metric.mem_ball, dist_self_add_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (half_pos hr), Complex.norm_I, mul_one]
        linarith
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, him, zero_add]
        linarith
    · exact ⟨a₀, Metric.mem_ball_self hr, him⟩
  have ha₁_spec := hball (Metric.mem_ball.mp ha₁_ball)
  have ha₁_ne_one : a₁ ≠ 1 := fun h => ha₁_im (by rw [h, Complex.one_im])
  have ha₁_slit : a₁ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr ha₁_im)
  have hℓ₁_ne : ℓ a₁ ≠ 0 := by
    intro h0
    have h1 : Complex.exp (ℓ a₁ * g a₁) = a₁ := ha₁_spec.2.2.2.eq_of_nhds
    rw [h0, zero_mul, Complex.exp_zero] at h1
    exact ha₁_ne_one h1.symm
  obtain ⟨z_germ, hz_ana, hz_exp⟩ := exists_analyticAt_log_of_ne_zero ha₁_spec.2.1 hℓ₁_ne
  have hz_elem : ElementaryGermAt (.log (.log e)) a₁ z_germ :=
    .log (.log ha₁_spec.1 ha₁_spec.2.1 ha₁_spec.2.2.1) hz_ana hz_exp
  have hexp_mul :
      (fun z => Complex.exp (ℓ z * g z)) =ᶠ[𝓝 a₁] (fun z => Complex.exp (Complex.log z)) :=
    ha₁_spec.2.2.2.trans (by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds ha₁_slit] with z hz
      exact (Complex.exp_log (Complex.slitPlane_ne_zero hz)).symm)
  obtain ⟨c₁, hc₁_eq, hc₁_exp⟩ := exists_const_add_of_exp_eq_nhds
    (ha₁_spec.2.1.mul ha₁_spec.1.analyticAt) (analyticAt_complex_log ha₁_slit) hexp_mul
  have hlog_c₁_ne : Complex.log a₁ + c₁ ≠ 0 := by
    intro h0
    have h1 : Complex.exp (Complex.log a₁ + c₁) = 1 := by rw [h0, Complex.exp_zero]
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero ha₁_slit), hc₁_exp,
      mul_one] at h1
    exact ha₁_ne_one h1
  let b₁ : ℂ := Complex.log (Complex.log a₁ + c₁)
  have hb₁_exp : Complex.exp b₁ = Complex.log a₁ + c₁ := Complex.exp_log hlog_c₁_ne
  have hb₁_dexp : doubleExp b₁ = a₁ := by
    rw [doubleExp_apply, hb₁_exp, Complex.exp_add,
      Complex.exp_log (Complex.slitPlane_ne_zero ha₁_slit), hc₁_exp, mul_one]
  have hdexp_ana : AnalyticAt ℂ doubleExp b₁ := by
    have hde : doubleExp = fun z => Complex.exp (Complex.exp z) := funext doubleExp_apply
    rw [hde]; exact (Complex.differentiable_exp.comp Complex.differentiable_exp).analyticAt b₁
  have hlog_dexp_eq : (fun w => Complex.log (doubleExp w) + c₁) =ᶠ[𝓝 b₁] Complex.exp := by
    have hlog_dexp_ana : AnalyticAt ℂ (fun w => Complex.log (doubleExp w) + c₁) b₁ :=
      (AnalyticAt.comp_of_eq (analyticAt_complex_log (hb₁_dexp ▸ ha₁_slit)) hdexp_ana
        hb₁_dexp).add analyticAt_const
    have hexp_eq :
        (fun w => Complex.exp (Complex.log (doubleExp w) + c₁)) =ᶠ[𝓝 b₁]
        (fun w => Complex.exp (Complex.exp w)) := by
      filter_upwards [hdexp_ana.continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (hb₁_dexp ▸ ha₁_slit))] with w hw
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hw), hc₁_exp, mul_one,
        doubleExp_apply]
    obtain ⟨c, hc_eq, _⟩ := exists_const_add_of_exp_eq_nhds
      hlog_dexp_ana (Complex.differentiable_exp.analyticAt b₁) hexp_eq
    have hc0 : c = 0 := by
      have hb₁_val : Complex.log (doubleExp b₁) + c₁ = Complex.exp b₁ := by
        rw [hb₁_dexp, hb₁_exp]
      linear_combination -hc_eq.eq_of_nhds + hb₁_val
    filter_upwards [hc_eq] with w hw
    rw [hw, hc0, add_zero]
  let Z : ℂ → ℂ := z_germ ∘ doubleExp
  obtain ⟨e_exp, he_exp⟩ :=
    (isElementaryGermAt_def b₁ doubleExp).mp (isElementaryGermAt_doubleExp b₁)
  have hZ_elem : ElementaryGermAt ((ElementaryExpr.log (.log e)).comp e_exp) b₁ Z :=
    (hb₁_dexp ▸ hz_elem : ElementaryGermAt (.log (.log e)) (doubleExp b₁) z_germ).comp he_exp
  have hcont_dexp : Tendsto doubleExp (𝓝 b₁) (𝓝 a₁) := by
    rw [← hb₁_dexp]; exact hdexp_ana.continuousAt
  have hexp_expAdd : (fun w => Complex.exp (expAddMap (Z w))) =ᶠ[𝓝 b₁] (fun w => Complex.exp w)
    := by
    filter_upwards [hz_exp.comp_tendsto hcont_dexp, ha₁_spec.2.2.1.comp_tendsto hcont_dexp,
      hc₁_eq.comp_tendsto hcont_dexp, hlog_dexp_eq] with w hw1 hw2 hw3 hw4
    dsimp only [Function.comp_apply, Z, Pi.mul_apply] at hw1 hw2 hw3 ⊢
    rw [expAddMap_apply, Complex.exp_add, hw1, hw2, hw3, hw4]
  obtain ⟨c₂, hc₂_eq, _⟩ := exists_const_add_of_exp_eq_nhds
    ((differentiable_expAddMap.analyticAt _).comp hZ_elem.analyticAt) analyticAt_id hexp_expAdd
  obtain ⟨δ, hδ, hδ_ball⟩ :=
    Metric.eventually_nhds_iff.mp (hZ_elem.eventually_shift.and hc₂_eq.eventuallyEq_nhds)
  have ⟨b₂, hb₂_ball, hb₂_re⟩ : ∃ b₂ ∈ Metric.ball b₁ δ, (b₂ + c₂).re ≠ -1 := by
    by_cases hre : (b₁ + c₂).re = -1
    · refine ⟨b₁ + ((δ / 2 : ℝ) : ℂ), ?_, by
        rw [Complex.add_re] at hre; simp only [Complex.add_re, Complex.ofReal_re]; linarith⟩
      simp only [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ)]
      linarith
    · exact ⟨b₁, Metric.mem_ball_self hδ, hre⟩
  let b₂' := b₂ + c₂
  have hZ_b₂ : ElementaryGermAt ((ElementaryExpr.log (.log e)).comp e_exp) (b₂' - c₂) Z := by
    rw [show b₂' - c₂ = b₂ by simp [b₂']]; exact (hδ_ball (Metric.mem_ball.mp hb₂_ball)).1
  refine not_exists_elementaryGermAt_expAddMap_eq (mem_regularValues_of_re_ne_neg_one hb₂_re)
    ((isElementaryGermAt_def b₂' (fun w => Z (w - c₂))).mpr
      ⟨_, ElementaryGermAt.comp (a₀ := b₂') (g₂ := fun w => w - c₂) hZ_b₂
        (.sub (.var b₂' EventuallyEq.rfl) (.const c₂ b₂' EventuallyEq.rfl) EventuallyEq.rfl)⟩)
    (?_)
  have hcont_sub : Tendsto (fun w : ℂ => w - c₂) (𝓝 b₂') (𝓝 b₂) := by
    have h1 : Tendsto (fun w : ℂ => w - c₂) (𝓝 b₂') (𝓝 (b₂' - c₂)) :=
      (continuous_id.sub continuous_const).continuousAt
    simpa [b₂'] using h1
  filter_upwards [((hδ_ball (Metric.mem_ball.mp hb₂_ball)).2).comp_tendsto hcont_sub] with w hw
  simpa [id_eq] using hw

/-- **Semantic Insolvability of $x^x = a$ (Complex Germ Form, `solvability.tex:59–67, 123–124`)**:
No elementary germ `g` at `a₀ ∈ ℂ` can satisfy `(g a) ^ (g a) = a` on a neighborhood of `a₀`. -/
theorem not_exists_elementaryGermAt_cpow_self
    {a₀ : ℂ} {g : ℂ → ℂ} (hg : IsElementaryGermAt a₀ g)
    (hsol : (fun a => (g a) ^ (g a)) =ᶠ[𝓝 a₀] id) : False := by
  rcases (isElementaryGermAt_def a₀ g).mp hg with ⟨e, he⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (he.eventually_shift.and (he.analyticAt.eventually_analyticAt.and hsol.eventuallyEq_nhds))
  have ⟨a₁, ha₁_ball, ha₁_im⟩ : ∃ a₁ ∈ Metric.ball a₀ r, (g a₁).im ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hdiff : DifferentiableOn ℂ g (Metric.ball a₀ r) := fun a ha =>
      (hball (Metric.mem_ball.mp ha)).2.1.differentiableAt.differentiableWithinAt
    have hderiv : ∀ a ∈ Metric.ball a₀ r, deriv g a = 0 := by
      intro a ha
      have hd := (hball (Metric.mem_ball.mp ha)).2.1.differentiableAt.hasDerivAt
      have hdf :
          HasFDerivAt g
            ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g a)).restrictScalars ℝ) a :=
        hd.hasFDerivAt.restrictScalars ℝ
      have hdf0 :
          HasFDerivAt g
            ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g a)).restrictScalars ℝ)
            (a + ((0 : ℝ) : ℂ)) := by simpa using hdf
      have hdf0_i :
          HasFDerivAt g
            ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g a)).restrictScalars ℝ)
            (a + ((0 : ℝ) : ℂ) * Complex.I) := by simpa using hdf
      have hre_line := hdf0.comp_hasDerivAt (0 : ℝ) ((Complex.ofRealCLM.hasDerivAt).const_add a)
      have h1 : HasDerivAt (fun t : ℝ => a + (t : ℂ) * Complex.I) Complex.I 0 := by
        have hmul : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) 0 :=
          (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
        simpa using hmul.const_add a
      have him_line := hdf0_i.comp_hasDerivAt (0 : ℝ) h1
      have hre_eq0 : (fun t : ℝ => (g (a + (t : ℂ))).im) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards
          [(continuous_const.add Complex.continuous_ofReal).continuousAt.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (by simpa using ha))] with t ht
        exact hnone _ ht
      have him_eq0 : (fun t : ℝ => (g (a + (t : ℂ) * Complex.I)).im) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards [(continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)).continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (by simpa using ha))] with t ht
        exact hnone _ ht
      have hd_im0 : HasDerivAt (fun t : ℝ => (g (a + (t : ℂ))).im) (deriv g a).im 0 := by
        convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hre_line <;> simp
      have hd_re0 : HasDerivAt (fun t : ℝ => (g (a + (t : ℂ) * Complex.I)).im)
          (deriv g a).re 0 := by
        convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) him_line <;>
          simp [Complex.mul_im]
      exact Complex.ext
        (hd_re0.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq him_eq0))
        (hd_im0.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hre_eq0))
    let a₂ : ℂ := a₀ + ((r / 2 : ℝ) : ℂ)
    have ha₂_ball : a₂ ∈ Metric.ball a₀ r := by
      simp only [a₂, Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]; linarith
    have hg_eq := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball a₀ r).isPreconnected hdiff hderiv ha₂_ball (Metric.mem_ball_self hr)
    have ha₂_sol : (g a₂) ^ (g a₂) = a₂ := (hball (Metric.mem_ball.mp ha₂_ball)).2.2.eq_of_nhds
    have ha₀_sol : (g a₀) ^ (g a₀) = a₀ :=
      (hball (Metric.mem_ball.mp (Metric.mem_ball_self hr))).2.2.eq_of_nhds
    have hdiff_a : a₂ = a₀ := by rw [← ha₂_sol, ← ha₀_sol, hg_eq]
    have hr0 : r / 2 = 0 := Complex.ofReal_eq_zero.mp (by linear_combination hdiff_a)
    linarith
  have ha₁_spec := hball (Metric.mem_ball.mp ha₁_ball)
  have hg₁_slit : g a₁ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr ha₁_im)
  have hg_mem_slit : ∀ᶠ a in 𝓝 a₁, g a ∈ Complex.slitPlane :=
    ha₁_spec.2.1.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hg₁_slit)
  refine not_exists_elementaryGermAt_exp_log_mul_self
    ((isElementaryGermAt_def a₁ g).mpr ⟨e, ha₁_spec.1⟩)
    ((analyticAt_complex_log hg₁_slit).comp ha₁_spec.2.1) ?_ ?_
  · filter_upwards [hg_mem_slit] with a ha; exact Complex.exp_log (Complex.slitPlane_ne_zero ha)
  · filter_upwards [hg_mem_slit, ha₁_spec.2.2] with a ha_slit ha_sol
    dsimp only [Function.comp_apply]
    rw [← Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero ha_slit)]
    exact ha_sol

/-- **Semantic Insolvability of $x^x = a$ (Open-Domain Complex Form,
`solvability.tex:59–67, 123–124`)**:
No elementary germ `g` at a point `a₀ ∈ U` of an open set `U ⊆ ℂ` can satisfy
`(g a) ^ (g a) = a` for all `a ∈ U`. -/
theorem not_exists_elementaryOn_cpow_self
    {U : Set ℂ} (hU : IsOpen U) {a₀ : ℂ} (ha₀ : a₀ ∈ U)
    {g : ℂ → ℂ} (hg : IsElementaryGermAt a₀ g)
    (hsol : ∀ a ∈ U, (g a) ^ (g a) = a) : False :=
  not_exists_elementaryGermAt_cpow_self hg
    (eventuallyEq_of_mem (hU.mem_nhds ha₀) hsol)

/-- **Semantic Insolvability of $x^x = a$ (Real Analytic Branch Form,
`solvability.tex:59–67, 123–124`)**:
No elementary germ `g` at `(a₀ : ℂ)` ($a₀ > 1$) can take positive real values satisfying
`x ^ x = a` on a real neighborhood of `a₀`. -/
theorem not_exists_elementaryOn_real_rpow_self
    {a₀ : ℝ} (ha₀ : 1 < a₀) {g : ℂ → ℂ} (hg : IsElementaryGermAt (a₀ : ℂ) g)
    (hreal : ∀ᶠ a : ℝ in 𝓝 a₀,
      (g (a : ℂ)).im = 0 ∧ 0 < (g (a : ℂ)).re ∧ (g (a : ℂ)).re ^ (g (a : ℂ)).re = a) :
    False := by
  let b₀ : ℝ := realDoubleLog a₀
  have hb₀_exp : realDoubleExp b₀ = a₀ := realDoubleExp_realDoubleLog ha₀
  have hb₀_dexp : doubleExp (b₀ : ℂ) = (a₀ : ℂ) := by
    rw [doubleExp_apply, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← realDoubleExp_apply]
    exact congrArg Complex.ofReal hb₀_exp
  have ha₀_real := hreal.self_of_nhds
  have hga₀_gt_one : 1 < (g (a₀ : ℂ)).re := by
    by_contra hle; push Not at hle
    have hpow := Real.rpow_le_one (le_of_lt ha₀_real.2.1) hle (le_of_lt ha₀_real.2.1)
    linarith [ha₀_real.2.2]
  have hga₀_eq : g (a₀ : ℂ) = ((g (a₀ : ℂ)).re : ℂ) := Complex.ext rfl ha₀_real.1
  have hga₀_slit : g (a₀ : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (lt_trans zero_lt_one hga₀_gt_one))
  have hlog_ga₀_slit : Complex.log (g (a₀ : ℂ)) ∈ Complex.slitPlane := by
    have hlog_eq : Complex.log (g (a₀ : ℂ)) = (Real.log (g (a₀ : ℂ)).re : ℂ) := by
      nth_rw 1 [hga₀_eq]; exact (Complex.ofReal_log (le_of_lt ha₀_real.2.1)).symm
    rw [hlog_eq, Complex.mem_slitPlane_iff, Complex.ofReal_re]
    exact Or.inl (Real.log_pos hga₀_gt_one)
  obtain ⟨e_g, he_g⟩ := (isElementaryGermAt_def (a₀ : ℂ) g).mp hg
  obtain ⟨e_exp, he_exp⟩ :=
    (isElementaryGermAt_def (b₀ : ℂ) doubleExp).mp (isElementaryGermAt_doubleExp (b₀ : ℂ))
  let h : ℂ → ℂ := doubleLog ∘ g ∘ doubleExp
  have hh_elem_at : ElementaryGermAt (doubleLogExpr.comp (e_g.comp e_exp)) (b₀ : ℂ) h :=
    ElementaryGermAt.comp (by
      simpa [Function.comp_apply, hb₀_dexp] using
        ElementaryGermAt.of_eval_doubleLog hga₀_slit hlog_ga₀_slit)
      (ElementaryGermAt.comp (by rw [hb₀_dexp]; exact he_g) he_exp)
  have hH_ana : AnalyticAt ℂ (fun w => expAddMap (h w)) (b₀ : ℂ) :=
    (differentiable_expAddMap.analyticAt _).comp hh_elem_at.analyticAt
  have hdexp_tendsto : Tendsto realDoubleExp (𝓝 b₀) (𝓝 a₀) := by
    rw [← hb₀_exp]; have hde : realDoubleExp = fun x => Real.exp (Real.exp x) :=
      funext realDoubleExp_apply
    rw [hde]; exact (Real.continuous_exp.comp Real.continuous_exp).continuousAt
  have hreal_b : ∀ᶠ b : ℝ in 𝓝 b₀, expAddMap (h (b : ℂ)) = (b : ℂ) := by
    filter_upwards [hdexp_tendsto.eventually hreal] with b hb
    have h1_a : 1 < realDoubleExp b := one_lt_realDoubleExp b
    have hx_gt_one : 1 < (g ((realDoubleExp b : ℝ) : ℂ)).re := by
      by_contra hle; push Not at hle
      have hpow := Real.rpow_le_one (le_of_lt hb.2.1) hle (le_of_lt hb.2.1)
      linarith [hb.2.2]
    have hreal_exp : realExpAddMap (realDoubleLog (g ((realDoubleExp b : ℝ) : ℂ)).re) = b := by
      rw [(real_rpow_self_eq_iff_realExpAddMap hx_gt_one h1_a).mp hb.2.2,
        realDoubleLog_realDoubleExp]
    have hdexp_c : doubleExp (b : ℂ) = ((realDoubleExp b : ℝ) : ℂ) := by
      rw [doubleExp_apply, realDoubleExp_apply, Complex.ofReal_exp, Complex.ofReal_exp]
    have hg_c : g (doubleExp (b : ℂ)) = (((g ((realDoubleExp b : ℝ) : ℂ)).re : ℝ) : ℂ) := by
      rw [hdexp_c]; exact Complex.ext rfl hb.1
    change expAddMap (doubleLog (g (doubleExp (b : ℂ)))) = (b : ℂ)
    rw [hg_c, doubleLog_apply, ← Complex.ofReal_log (le_of_lt hb.2.1),
      ← Complex.ofReal_log (le_of_lt (Real.log_pos hx_gt_one)), ← realDoubleLog_apply,
      expAddMap_ofReal, hreal_exp]
  have hH_sol : (fun w => expAddMap (h w)) =ᶠ[𝓝 (b₀ : ℂ)] id := by
    change ∀ᶠ w in 𝓝 (b₀ : ℂ), expAddMap (h w) = id w
    rw [← hH_ana.frequently_eq_iff_eventually_eq analyticAt_id]
    obtain ⟨ε, hε, hball_ε⟩ := Metric.eventually_nhds_iff.mp hreal_b
    rw [Filter.frequently_iff]
    intro U hU
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU with ⟨S, hS, hS_sub⟩
    rcases Metric.mem_nhds_iff.mp hS with ⟨δ, hδ, hδ_sub⟩
    let n_rad := min (ε / 2) (δ / 2)
    have hn_pos : 0 < n_rad := lt_min (half_pos hε) (half_pos hδ)
    refine ⟨((b₀ + n_rad : ℝ) : ℂ), hS_sub ⟨hδ_sub ?_, ?_⟩, hball_ε ?_⟩
    · simp only [Metric.mem_ball, Complex.ofReal_add, dist_self_add_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hn_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]; linarith
    · simp only [Real.dist_eq, add_sub_cancel_left, abs_of_pos hn_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact not_exists_elementaryGermAt_expAddMap_eq
    (mem_regularValues_of_im_eq_zero (Complex.ofReal_im b₀))
    ((isElementaryGermAt_def (b₀ : ℂ) h).mpr ⟨_, hh_elem_at⟩) hH_sol

/-! ### 5. Non-Vacuity Witnesses -/

/-- The map $f(z) = z + e^z$ admits a genuine holomorphic inverse germ at $0$ taking the value
`realRoot` (`solvability.tex:87–92`). -/
theorem exists_analyticAt_expAddMap_eq_zero :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = (realRoot : ℂ) ∧
      (fun w => expAddMap (g w)) =ᶠ[𝓝 0] id := by
  have hderiv : HasStrictDerivAt expAddMap (1 + Complex.exp (realRoot : ℂ)) (realRoot : ℂ) := by
    have h : expAddMap = fun w => w + Complex.exp w := funext expAddMap_apply
    rw [h]
    exact (hasStrictDerivAt_id (realRoot : ℂ)).add (Complex.hasStrictDerivAt_exp (realRoot : ℂ))
  have hne : 1 + Complex.exp (realRoot : ℂ) ≠ 0 := by
    rw [exp_ofReal_realRoot, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [realRoot_neg])
  let g := hderiv.localInverse expAddMap (1 + Complex.exp (realRoot : ℂ)) (realRoot : ℂ) hne
  have hana_f : AnalyticAt ℂ expAddMap (realRoot : ℂ) := differentiable_expAddMap.analyticAt _
  have hg_ana : AnalyticAt ℂ g (expAddMap (realRoot : ℂ)) :=
    HasStrictFDerivAt.analyticAt_localInverse (hderiv.hasStrictFDerivAt_equiv hne) hana_f
  have hg_val : g (expAddMap (realRoot : ℂ)) = (realRoot : ℂ) :=
    (hderiv.hasStrictFDerivAt_equiv hne).localInverse_apply_image
  have hg_sol : (fun w => expAddMap (g w)) =ᶠ[𝓝 (expAddMap (realRoot : ℂ))] id :=
    hderiv.eventually_right_inverse hne
  rw [expAddMap_realRoot] at hg_ana hg_val hg_sol
  exact ⟨g, hg_ana, hg_val, hg_sol⟩

/-- The equation $x^x = a$ admits a genuine holomorphic inverse germ at $4$ taking the value $2$. -/
theorem exists_analyticAt_cpow_self_eq :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 4 ∧ g 4 = 2 ∧
      (fun a => (g a) ^ (g a)) =ᶠ[𝓝 (4 : ℂ)] id := by
  let f : ℂ → ℂ := fun z => Complex.exp (Complex.log z * z)
  have h2_slit : (2 : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hf_ana : AnalyticAt ℂ f 2 :=
    (Complex.differentiable_exp.analyticAt _).comp
      ((analyticAt_complex_log h2_slit).mul analyticAt_id)
  have hf2 : f 2 = 4 := by
    rw [show f 2 = (2 : ℂ) ^ (2 : ℂ) from (Complex.cpow_def_of_ne_zero (by norm_num) 2).symm]
    norm_num
  have hmul_sderiv :
      HasStrictDerivAt (fun z : ℂ => Complex.log z * z) (1 + Complex.log 2) 2 := by
    have h := (Complex.hasStrictDerivAt_log h2_slit).mul (hasStrictDerivAt_id 2)
    change HasStrictDerivAt (fun z : ℂ => Complex.log z * z)
      ((2 : ℂ)⁻¹ * 2 + Complex.log 2 * 1) 2 at h
    simpa [inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)] using h
  have hf_sderiv : HasStrictDerivAt f (4 * (1 + Complex.log 2)) 2 := by
    simpa [f, hf2] using hmul_sderiv.cexp
  have hne : 4 * (1 + Complex.log 2) ≠ 0 := by
    have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
    rw [hlog2]
    have h1 : (1 : ℂ) + (Real.log 2 : ℂ) = ((1 + Real.log 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1]
    exact mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt
        (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])))
  let g := hf_sderiv.localInverse f (4 * (1 + Complex.log 2)) 2 hne
  have hg_ana : AnalyticAt ℂ g (f 2) :=
    HasStrictFDerivAt.analyticAt_localInverse (hf_sderiv.hasStrictFDerivAt_equiv hne) hf_ana
  have hg_val : g (f 2) = 2 :=
    (hf_sderiv.hasStrictFDerivAt_equiv hne).localInverse_apply_image
  have hg_f_sol : (fun a => f (g a)) =ᶠ[𝓝 (f 2)] id :=
    hf_sderiv.eventually_right_inverse hne
  rw [hf2] at hg_ana hg_val hg_f_sol
  have hg_ne_zero : ∀ᶠ a in 𝓝 (4 : ℂ), g a ≠ 0 :=
    hg_ana.continuousAt.eventually_ne (by rw [hg_val]; norm_num)
  have hg_sol : (fun a => (g a) ^ (g a)) =ᶠ[𝓝 (4 : ℂ)] id := by
    filter_upwards [hg_ne_zero, hg_f_sol] with a hne_a hsol_a
    rw [Complex.cpow_def_of_ne_zero hne_a]
    exact hsol_a
  exact ⟨g, hg_ana, hg_val, hg_sol⟩

/-- The Section 2.1 transforms `doubleExp` (at $0$) and `doubleLog` (at $4$) are genuine
elementary germs. -/
theorem exists_isElementaryGermAt_transforms :
    IsElementaryGermAt (0 : ℂ) doubleExp ∧ IsElementaryGermAt (4 : ℂ) doubleLog := by
  have h4_slit : (4 : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hlog4_slit : Complex.log (4 : ℂ) ∈ Complex.slitPlane := by
    have hlog4_eq : Complex.log (4 : ℂ) = (Real.log 4 : ℂ) := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
    rw [hlog4_eq, Complex.mem_slitPlane_iff, Complex.ofReal_re]
    exact Or.inl (Real.log_pos (by norm_num))
  exact ⟨isElementaryGermAt_doubleExp 0,
    (isElementaryGermAt_def 4 doubleLog).mpr
      ⟨doubleLogExpr, .of_eval_doubleLog h4_slit hlog4_slit⟩⟩

end Papers.arxiv_2312_02174

end
