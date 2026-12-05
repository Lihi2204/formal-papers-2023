module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.MainResults
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples $\mathsf{SM}_{k,l}$, Example `example L2`, and $m$-VCA Product Counterexamples

This module formalizes the concrete benchmark examples and the `corollary OCA` monoid-product
discrepancy witnesses of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"*
(Göller & Grosshans, `arXiv:2302.13116`):

* Counterexamples `paperVCAMul_not_right_id` and `paperVCAMul_not_assoc` to the literal third
  component $(g_{\min(i+j,m)} \circ g'_{\min(i+j+j',m)})$ printed at `longversion.tex:6801` in
  the proof of Corollary `corollary OCA` (showing why the corrected associative formula
  $g_i \circ g'_{\min(i+j,m)}$ is used in `VCAMonoid`).
* **Example `example SM`** (`longversion.tex:732`): finite aperiodic $\mathrm{Ext}$-algebra
  `smExtAlgebra k l` over the `(2 * max k l + 1)`-element monoid `SMElem (max k l - 1)`
  recognizing $\mathsf{SM}_{k,l}$, proving `smLang_isVPL`, `smLang_quasiAperiodic`,
  `smLang_quasiCounterfree`, `smGrammar_contexts_wls`, `smGrammar_contexts_not_ls`, and
  `smLang_intermediate` for all positive integers $k \neq l$.
* **Example `example L2`** (`longversion.tex:1374–1484`) and the running example
  (`longversion.tex:2505`): the 5-element monoid `SMElem 1` and 13-element context monoid
  `sm12ExtAlgebra.O` recognizing $\mathsf{SM}_{1,2}$, together with `sm12_weaklyLengthSynchronous`
  and `sm12_not_lengthSynchronous`.

## Main definitions

* `paperVCAMul`, `SMElem`, `opSM`, `smExtAlgebra`, `smExtHom`, `sm12ExtAlgebra`

## Main results

* `paperVCAMul_not_right_id`, `paperVCAMul_not_assoc`
* `smExtHom_recognizes`, `smExtAlgebra_isAperiodic`, `smLang_isVPL`, `smLang_quasiAperiodic`,
  `smLang_quasiCounterfree`, `smGrammar_contexts_wls`, `smGrammar_contexts_not_ls`,
  `smLang_intermediate`
* `sm12_card_R`, `sm12_card_O`, `example_L2_recognizes_sm12`, `sm12_weaklyLengthSynchronous`,
  `sm12_not_lengthSynchronous`
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Counterexamples to the literal `longversion.tex:6801` $m$-VCA monoid product -/

/-- The literal product $\odot_{\mathcal{M}}$ printed at `longversion.tex:6800–6801`, whose third
component applies $g_{\min(i+j, m)} \circ g'_{\min(i+j+j', m)}$ instead of
$g_i \circ g'_{\min(i+j, m)}$. -/
@[expose] def paperVCAMul {Q : Type*} {m : ℕ} (a b : VCAMonoid Q m) : VCAMonoid Q m where
  delta := ⟨min (a.delta.val + b.delta.val) m, by omega⟩
  fwd := fun i q => b.fwd ⟨min (i.val + a.delta.val) m, by omega⟩ (a.fwd i q)
  bwd := fun i q =>
    a.bwd ⟨min (i.val + a.delta.val) m, by omega⟩
      (b.bwd ⟨min (i.val + a.delta.val + b.delta.val) m, by omega⟩ q)

/-- Counterexample showing `(0, id, id)` is not a right identity for the literal product
`paperVCAMul` printed at `longversion.tex:6801`. -/
theorem paperVCAMul_not_right_id :
    ∃ a : VCAMonoid Bool 1, paperVCAMul a 1 ≠ a := by
  let a : VCAMonoid Bool 1 :=
    ⟨⟨1, by omega⟩, fun _ => id, fun i q => if i.val = 0 then !q else q⟩
  refine ⟨a, fun h => ?_⟩
  have h0 := congrArg (fun x : VCAMonoid Bool 1 => x.bwd ⟨0, by omega⟩ false) h
  have hL : (paperVCAMul a 1).bwd ⟨0, by omega⟩ false = false := rfl
  have hR : a.bwd ⟨0, by omega⟩ false = true := rfl
  rw [hL, hR] at h0
  cases h0

/-- Counterexample showing the literal product `paperVCAMul` printed at `longversion.tex:6801`
is not associative. -/
theorem paperVCAMul_not_assoc :
    ∃ a b c : VCAMonoid Bool 2,
      paperVCAMul (paperVCAMul a b) c ≠ paperVCAMul a (paperVCAMul b c) := by
  let a : VCAMonoid Bool 2 :=
    ⟨⟨1, by omega⟩, fun _ => id, fun i q => if i.val = 1 then !q else q⟩
  let b : VCAMonoid Bool 2 := 1
  let c : VCAMonoid Bool 2 := ⟨⟨1, by omega⟩, fun _ => id, fun _ => id⟩
  refine ⟨a, b, c, fun h => ?_⟩
  have h0 := congrArg (fun x : VCAMonoid Bool 2 => x.bwd ⟨0, by omega⟩ false) h
  have hL : (paperVCAMul (paperVCAMul a b) c).bwd ⟨0, by omega⟩ false = false := rfl
  have hR : (paperVCAMul a (paperVCAMul b c)).bwd ⟨0, by omega⟩ false = true := rfl
  rw [hL, hR] at h0
  cases h0

/-! ### Explicit `FinEnum` instance for `SMAlphabet` -/

/-- Explicit `FinEnum` instance on `SMAlphabet`. -/
instance instFinEnumSMAlphabet : FinEnum SMAlphabet :=
  FinEnum.ofList [.a, .c, .b1, .b2] fun ch => by cases ch <;> simp

/-! ### Finite aperiodic $\mathrm{Ext}$-algebra for $\mathsf{SM}_{k,l}$ (`example SM`,
  `example L2`) -/

/-- The `(2 * (n + 1) + 1)`-element syntactic monoid carrier for $\mathsf{SM}_{k,l}$ with
`n = max k l - 1`: `cs r` represents $c^r$, `csPair r` represents $c^r u$ for nonempty
$u \in \mathsf{SM}_{k,l}$, and `dead` is the absorbing zero element. -/
inductive SMElem (n : ℕ) : Type
  /-- Represents $c^r$ for $0 \le r \le n$ (`cs 0` is the monoid identity $\varepsilon$). -/
  | cs (r : Fin (n + 1))
  /-- Represents $c^r u$ with $u \in \mathsf{SM}_{k,l} \setminus \{\varepsilon\}$. -/
  | csPair (r : Fin (n + 1))
  /-- Absorbing zero element (representing $a c b_1$ in Example `example L2`). -/
  | dead
  deriving DecidableEq, Repr

namespace SMElem

/-- Explicit `FinEnum` instance on `SMElem n`. -/
instance instFinEnum (n : ℕ) : FinEnum (SMElem n) :=
  FinEnum.ofList
    ((FinEnum.toList (Fin (n + 1))).map SMElem.cs ++
     (FinEnum.toList (Fin (n + 1))).map SMElem.csPair ++ [.dead])
    fun x => by cases x <;> simp

/-- Multiplication on `SMElem n` matching the table of Example `example L2` when `n = 1`. -/
@[expose] def mul {n : ℕ} : SMElem n → SMElem n → SMElem n
  | .cs r₁, .cs r₂ => if h : r₁.val + r₂.val ≤ n then .cs ⟨r₁.val + r₂.val, by omega⟩ else .dead
  | .cs r₁, .csPair r₂ =>
      if h : r₁.val + r₂.val ≤ n then .csPair ⟨r₁.val + r₂.val, by omega⟩ else .dead
  | .csPair r₁, .cs r₂ => if r₂.val = 0 then .csPair r₁ else .dead
  | _, _ => .dead

/-- Monoid instance on `SMElem n` with identity `cs 0`. -/
instance instMonoid (n : ℕ) : Monoid (SMElem n) where
  one := .cs ⟨0, Nat.zero_lt_succ n⟩
  mul := mul
  mul_assoc a b c := by
    change SMElem.mul (SMElem.mul a b) c = SMElem.mul a (SMElem.mul b c)
    cases a with
    | dead => cases b <;> cases c <;> rfl
    | csPair r₁ =>
      cases b with
      | dead => cases c <;> rfl
      | csPair r₂ =>
        cases c with
        | dead => rfl
        | csPair _ => rfl
        | cs r₃ => dsimp only [mul]; split_ifs <;> rfl
      | cs r₂ =>
        cases c with
        | dead => simp [mul]
        | csPair r₃ => dsimp only [mul]; split_ifs <;> rfl
        | cs r₃ =>
          dsimp only [mul]
          by_cases h2 : r₂.val = 0
          · have hr3 : r₃.val ≤ n := Nat.lt_succ_iff.mp r₃.isLt
            by_cases h3 : r₃.val = 0
            · simp [h2, h3]
            · simp [h2, h3, hr3]
          · by_cases h23 : r₂.val + r₃.val ≤ n
            · simp [h2, h23]
            · simp [h2, h23]
    | cs r₁ =>
      cases b with
      | dead => cases c <;> rfl
      | csPair r₂ =>
        cases c with
        | dead => simp [mul]
        | csPair r₃ => dsimp only [mul]; split_ifs <;> rfl
        | cs r₃ =>
          dsimp only [mul]
          by_cases h12 : r₁.val + r₂.val ≤ n <;> by_cases h3 : r₃.val = 0 <;>
            simp [h12, h3]
      | cs r₂ =>
        cases c with
        | dead => dsimp only [mul]; split_ifs <;> rfl
        | csPair r₃ =>
          dsimp only [mul]
          by_cases h12 : r₁.val + r₂.val ≤ n <;> by_cases h23 : r₂.val + r₃.val ≤ n
          · by_cases h123 : r₁.val + r₂.val + r₃.val ≤ n
            · have h123' : r₁.val + (r₂.val + r₃.val) ≤ n := by omega
              simp only [h12, h23, h123, h123', ↓reduceDIte, csPair.injEq, Fin.mk.injEq]
              omega
            · have h123' : ¬ r₁.val + (r₂.val + r₃.val) ≤ n := by omega
              simp only [h12, h23, h123, h123', ↓reduceDIte]
          · have h123 : ¬ r₁.val + r₂.val + r₃.val ≤ n := by omega
            simp only [h12, h23, h123, ↓reduceDIte]
          · have h123' : ¬ r₁.val + (r₂.val + r₃.val) ≤ n := by omega
            simp only [h12, h23, h123', ↓reduceDIte]
          · simp only [h12, h23, ↓reduceDIte]
        | cs r₃ =>
          dsimp only [mul]
          by_cases h12 : r₁.val + r₂.val ≤ n <;> by_cases h23 : r₂.val + r₃.val ≤ n
          · by_cases h123 : r₁.val + r₂.val + r₃.val ≤ n
            · have h123' : r₁.val + (r₂.val + r₃.val) ≤ n := by omega
              simp only [h12, h23, h123, h123', ↓reduceDIte, cs.injEq, Fin.mk.injEq]
              omega
            · have h123' : ¬ r₁.val + (r₂.val + r₃.val) ≤ n := by omega
              simp only [h12, h23, h123, h123', ↓reduceDIte]
          · have h123 : ¬ r₁.val + r₂.val + r₃.val ≤ n := by omega
            simp only [h12, h23, h123, ↓reduceDIte]
          · have h123' : ¬ r₁.val + (r₂.val + r₃.val) ≤ n := by omega
            simp only [h12, h23, h123', ↓reduceDIte]
          · simp only [h12, h23, ↓reduceDIte]
  one_mul a := by
    cases a with
    | cs r =>
      have h : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
      change (if h' : 0 + r.val ≤ n then SMElem.cs ⟨0 + r.val, by omega⟩ else SMElem.dead) =
        SMElem.cs r
      simp only [Nat.zero_add, h, ↓reduceDIte, Fin.eta]
    | csPair r =>
      have h : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
      change (if h' : 0 + r.val ≤ n then SMElem.csPair ⟨0 + r.val, by omega⟩ else SMElem.dead) =
        SMElem.csPair r
      simp only [Nat.zero_add, h, ↓reduceDIte, Fin.eta]
    | dead => rfl
  mul_one a := by
    cases a with
    | cs r =>
      have h : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
      change (if h' : r.val + 0 ≤ n then SMElem.cs ⟨r.val + 0, by omega⟩ else SMElem.dead) =
        SMElem.cs r
      simp only [Nat.add_zero, h, ↓reduceDIte, Fin.eta]
    | csPair r =>
      change (if (0 : ℕ) = 0 then SMElem.csPair r else SMElem.dead) = SMElem.csPair r
      simp
    | dead => rfl

/-- Strict rank function on `SMElem n` used to prove aperiodicity of `smExtAlgebra`. -/
private def rank {n : ℕ} : SMElem n → ℕ
  | .cs r => r.val
  | .csPair r => (n + 1) + r.val
  | .dead => 2 * n + 2

private theorem rank_lt_dead {n : ℕ} {x : SMElem n} (hx : x ≠ .dead) :
    rank x < 2 * n + 2 := by
  cases x with
  | cs r => dsimp only [rank]; omega
  | csPair r => dsimp only [rank]; omega
  | dead => exact absurd rfl hx

end SMElem

/-- Call-return operator on `SMElem n` matching $m$ internal $c$'s: maps `cs m` and `csPair m`
to `csPair 0` and all other elements to `dead`. -/
@[expose] def opSM (n : ℕ) (m : Fin (n + 1)) : Function.End (SMElem n) := fun x =>
  match x with
  | .cs r => if r = m then .csPair ⟨0, Nat.zero_lt_succ n⟩ else .dead
  | .csPair r => if r = m then .csPair ⟨0, Nat.zero_lt_succ n⟩ else .dead
  | .dead => .dead

/-- The finite $\mathrm{Ext}$-algebra $(R, O)$ recognizing $\mathsf{SM}_{k,l}$ (matching Example
`example L2` at `longversion.tex:1374–1484` when `k = 1, l = 2`). -/
@[expose] def smExtAlgebra (k l : ℕ) : ExtAlgebra (SMElem (max k l - 1)) where
  O := Submonoid.closure
    (Set.range (leftMul (R := SMElem (max k l - 1))) ∪
      Set.range (rightMul (R := SMElem (max k l - 1))) ∪
      { opSM (max k l - 1) ⟨min (k - 1) (max k l - 1), by omega⟩,
        opSM (max k l - 1) ⟨min (l - 1) (max k l - 1), by omega⟩ })
  leftMul_mem r := Submonoid.subset_closure (Or.inl (Or.inl ⟨r, rfl⟩))
  rightMul_mem r := Submonoid.subset_closure (Or.inl (Or.inr ⟨r, rfl⟩))

/-- The canonical free $\mathrm{Ext}$-algebra morphism into `smExtAlgebra k l`. -/
def smExtHom (k l : ℕ) : FreeExtHom smVPAlphabet (smExtAlgebra k l) :=
  freeExtHomOfGenerators
    (fun _ => if h : 1 ≤ max k l - 1 then .cs ⟨1, by omega⟩ else .dead)
    (fun _ b =>
      if b.1 = .b1 then
        ⟨opSM (max k l - 1) ⟨min (k - 1) (max k l - 1), by omega⟩,
          Submonoid.subset_closure (Or.inr (Set.mem_insert _ _))⟩
      else
        ⟨opSM (max k l - 1) ⟨min (l - 1) (max k l - 1), by omega⟩,
          Submonoid.subset_closure (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩)

/-- Action of `smExtHom k l` on the single internal letter `c`. -/
theorem smExtHom_int (k l : ℕ) (hc : smVPAlphabet.IsInt .c) :
    (smExtHom k l).toFunR ⟨[.c], .int hc⟩ =
      if h : 1 ≤ max k l - 1 then .cs ⟨1, by omega⟩ else .dead := by
  unfold smExtHom
  exact freeExtHomOfGenerators_int (E := smExtAlgebra k l) _ _ SMAlphabet.c hc

/-- Action of `smExtHom k l` on the call-return context `(a, b1)`. -/
theorem smExtHom_callRet_b1 (k l : ℕ) (ha : smVPAlphabet.IsCall .a)
    (hb : smVPAlphabet.IsRet .b1) :
    ((smExtHom k l).toFunO (Context.ofCallRet ha hb)).1 =
      opSM (max k l - 1) ⟨min (k - 1) (max k l - 1), by omega⟩ := by
  unfold smExtHom
  exact congrArg Subtype.val
    (freeExtHomOfGenerators_callRet (E := smExtAlgebra k l) _ _ SMAlphabet.a SMAlphabet.b1 ha hb)

/-- Action of `smExtHom k l` on the call-return context `(a, b2)`. -/
theorem smExtHom_callRet_b2 (k l : ℕ) (ha : smVPAlphabet.IsCall .a)
    (hb : smVPAlphabet.IsRet .b2) :
    ((smExtHom k l).toFunO (Context.ofCallRet ha hb)).1 =
      opSM (max k l - 1) ⟨min (l - 1) (max k l - 1), by omega⟩ := by
  unfold smExtHom
  exact congrArg Subtype.val
    (freeExtHomOfGenerators_callRet (E := smExtAlgebra k l) _ _ SMAlphabet.a SMAlphabet.b2 ha hb)

/-- Every word in `smLang k l` is well-matched. -/
theorem smLang_wellMatched {k l : ℕ} {w : List SMAlphabet} (hw : w ∈ smLang k l) :
    WellMatched smVPAlphabet w := by
  obtain ⟨bs, rfl⟩ := (smLang_mem_iff k l w).mp hw
  clear hw
  have hwm_rep : ∀ m : ℕ, WellMatched smVPAlphabet (List.replicate m SMAlphabet.c) := fun m => by
    induction m with
    | zero => exact .nil
    | succ m ih =>
      rw [List.replicate_succ]; exact .append (@WellMatched.int _ smVPAlphabet .c rfl) ih
  induction bs with
  | nil => exact .nil
  | cons b rest ih =>
    cases b
    · simpa [smPairWord_eq, smLeftBlock_eq, List.append_assoc] using
        @WellMatched.wrap _ smVPAlphabet .a .b2 _ rfl rfl (.append (hwm_rep (l - 1)) ih)
    · simpa [smPairWord_eq, smLeftBlock_eq, List.append_assoc] using
        @WellMatched.wrap _ smVPAlphabet .a .b1 _ rfl rfl (.append (hwm_rep (k - 1)) ih)

/-- Helper: every nonempty word in `smLang k l` is indecomposable as a concatenation of two
nonempty well-matched words. -/
private theorem smPairWord_wellMatched_split {k l : ℕ} (_hk : 0 < k) (_hl : 0 < l)
    {bs : List Bool} (hbs : bs ≠ []) {r : ℕ} {u v : List SMAlphabet}
    (hu : WellMatched smVPAlphabet u) (hv : WellMatched smVPAlphabet v)
    (heq : u ++ v = List.replicate r .c ++ smPairWord k l bs) :
    (∃ r₁ ≤ r, u = List.replicate r₁ .c ∧ v = List.replicate (r - r₁) .c ++ smPairWord k l bs) ∨
      (u = List.replicate r .c ++ smPairWord k l bs ∧ v = []) := by
  let L := bs.flatMap fun b => if b then smLeftBlock k else smLeftBlock l
  let R := bs.reverse.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2
  have hL_ne : L ≠ [] := by
    cases bs with
    | nil => exact absurd rfl hbs
    | cons b rest =>
      simp only [L, List.flatMap_cons]
      cases b <;> simp [smLeftBlock_eq]
  have hR_ne : R ≠ [] := by
    cases bs with
    | nil => exact absurd rfl hbs
    | cons b rest => simp [R]
  have hL_calls_pos : ∀ (p : List SMAlphabet), 0 < p.length → p.length ≤ L.length →
      0 < heightDelta smVPAlphabet (L.take p.length) := by
    intro p hp1 hp2
    have hfirst : L[0]'(List.length_pos_of_ne_nil hL_ne) = .a := by
      cases bs with
      | nil => exact absurd rfl hbs
      | cons b rest =>
        simp only [L, List.flatMap_cons]
        rw [List.getElem_append_left (by cases b <;> simp [smLeftBlock_eq])]
        cases b <;> simp [smLeftBlock_eq]
    have hno_ret : ∀ x ∈ L, x = .a ∨ x = .c := by
      intro x hx
      simp only [L, List.mem_flatMap] at hx
      obtain ⟨b, _, hxb⟩ := hx
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, smLeftBlock_eq, List.mem_cons,
        List.mem_replicate] at hxb
      · rcases hxb with rfl | ⟨_, rfl⟩ <;> simp
      · rcases hxb with rfl | ⟨_, rfl⟩ <;> simp
    have htake_ne : L.take p.length ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_take, min_eq_left hp2, List.length_nil] at this; omega
    cases htk : L.take p.length with
    | nil => exact absurd htk htake_ne
    | cons ch rest =>
      have hch : ch = .a := by
        have h0 := congrArg (fun l : List SMAlphabet => l[0]?) htk
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_take, hfirst] at h0
        simpa using h0.symm
      subst hch
      rw [heightDelta_cons]
      have hnn : 0 ≤ heightDelta smVPAlphabet rest := by
        have hsub : ∀ x ∈ rest, x = .a ∨ x = .c := fun x hx => by
          have hmem : x ∈ L.take p.length := by rw [htk]; exact List.mem_cons_of_mem _ hx
          exact hno_ret x (List.mem_of_mem_take hmem)
        clear htk
        induction rest with
        | nil => simp
        | cons y ys ihy =>
          rw [heightDelta_cons]
          have hy := hsub y List.mem_cons_self
          have hys := ihy fun z hz => hsub z (List.mem_cons_of_mem _ hz)
          rcases hy with rfl | rfl
          · change 0 ≤ 1 + heightDelta smVPAlphabet ys; omega
          · change 0 ≤ 0 + heightDelta smVPAlphabet ys; omega
      change 0 < 1 + heightDelta smVPAlphabet rest
      omega
  have hR_rets : ∀ x ∈ R, x = .b1 ∨ x = .b2 := by
    intro x hx
    simp only [R, List.mem_map] at hx
    obtain ⟨b, _, rfl⟩ := hx
    cases b <;> simp
  have hrep_hd : ∀ m, heightDelta smVPAlphabet (List.replicate m .c) = 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [List.replicate_succ, heightDelta_cons, ih]; rfl
  by_cases hur : u.length ≤ r
  · left
    refine ⟨u.length, hur, ?_, ?_⟩
    · have h1 := congrArg (List.take u.length) heq
      rw [List.take_left, List.take_append_of_le_length (by simp [hur]), List.take_replicate,
        min_eq_left hur] at h1
      exact h1
    · have h1 := congrArg (List.drop u.length) heq
      rw [List.drop_left, List.drop_append_of_le_length (by simp [hur]), List.drop_replicate] at h1
      exact h1
  · by_cases hv0 : v = []
    · right
      refine ⟨?_, hv0⟩
      simpa [hv0] using heq
    · exfalso
      have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv0
      have htot : u.length + v.length = r + L.length + R.length := by
        have := congrArg List.length heq
        simp only [smPairWord_eq, List.length_append, List.length_replicate] at this
        change u.length + v.length = r + (L.length + R.length) at this
        omega
      by_cases huL : u.length ≤ r + L.length
      · have hu_eq : u = List.replicate r .c ++ L.take (u.length - r) := by
          have h1 := congrArg (List.take u.length) heq
          rw [List.take_left, smPairWord_eq, List.take_append] at h1
          have hrep_le : (List.replicate r SMAlphabet.c).length ≤ u.length := by simp; omega
          rw [List.take_of_length_le hrep_le, List.length_replicate] at h1
          change u = List.replicate r .c ++ (L ++ R).take (u.length - r) at h1
          rw [List.take_append_of_le_length (by omega)] at h1
          exact h1
        have hhd := hu.heightDelta_eq_zero
        rw [hu_eq, heightDelta_append, hrep_hd, zero_add] at hhd
        have hpos := hL_calls_pos (List.replicate (u.length - r) .c) (by simp; omega)
          (by simp; omega)
        simp only [List.length_replicate] at hpos
        omega
      · have hv_eq : v = R.drop (R.length - v.length) := by
          have hle_rL : (List.replicate r SMAlphabet.c ++ L).length ≤ u.length := by
            simp only [List.length_append, List.length_replicate]; omega
          have h1 := congrArg (List.drop u.length) heq
          rw [List.drop_left, smPairWord_eq, ← List.append_assoc] at h1
          change v = ((List.replicate r SMAlphabet.c ++ L) ++ R).drop u.length at h1
          rw [List.drop_append, List.drop_eq_nil_of_le hle_rL, List.nil_append] at h1
          have hsub : u.length - (List.replicate r SMAlphabet.c ++ L).length =
              R.length - v.length := by
            simp only [List.length_append, List.length_replicate]; omega
          rw [hsub] at h1
          exact h1
        have hv_ne' : R.drop (R.length - v.length) ≠ [] := hv_eq ▸ hv0
        have hhd_neg : heightDelta smVPAlphabet v < 0 := by
          have hall : ∀ x ∈ v, x = .b1 ∨ x = .b2 := fun x hx => by
            rw [hv_eq] at hx; exact hR_rets x (List.mem_of_mem_drop hx)
          clear hv_eq hv_ne' heq hu hv hL_ne hR_ne hL_calls_pos hR_rets htot huL hur
          induction v with
          | nil => exact absurd rfl hv0
          | cons x xs ihx =>
            rw [heightDelta_cons]
            have hx_d : smVPAlphabet.letterDelta x = -1 := by
              rcases hall x List.mem_cons_self with rfl | rfl <;> rfl
            rw [hx_d]
            cases xs with
            | nil => simp
            | cons y ys =>
              have := ihx (by simp) (by simp) fun z hz => hall z (List.mem_cons_of_mem _ hz)
              omega
        have := hv.heightDelta_eq_zero
        omega

/-- Exact word-evaluation characterization of `smExtHom k l`. -/
private theorem smExtHom_eval_iff {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {w : List SMAlphabet} (hw : WellMatched smVPAlphabet w) :
    (∀ r : Fin (max k l - 1 + 1),
      (smExtHom k l).toFunR ⟨w, hw⟩ = .cs r ↔ w = List.replicate r.val .c) ∧
    (∀ r : Fin (max k l - 1 + 1),
      (smExtHom k l).toFunR ⟨w, hw⟩ = .csPair r ↔
        ∃ bs : List Bool, bs ≠ [] ∧ w = List.replicate r.val .c ++ smPairWord k l bs) := by
  let n := max k l - 1
  induction hw with
  | nil =>
    have h1 : (smExtHom k l).toFunR ⟨[], .nil⟩ = SMElem.cs ⟨0, Nat.zero_lt_succ _⟩ :=
      map_one (smExtHom k l).toFunR
    refine ⟨fun r => ?_, fun r => ?_⟩
    · rw [h1]
      constructor
      · intro h; injection h with hr; have : r.val = 0 := (congrArg Fin.val hr).symm
        rw [this]; rfl
      · intro h; have := congrArg List.length h
        simp only [List.length_nil, List.length_replicate] at this
        congr 1; exact Fin.ext this
    · rw [h1]
      constructor
      · intro h; cases h
      · rintro ⟨bs, hbs, h⟩
        have hlen := congrArg List.length h
        simp only [List.length_nil, List.length_append, smPairWord_eq, List.length_map,
          List.length_reverse] at hlen
        have := List.length_pos_of_ne_nil hbs; omega
  | @int x hx =>
    have hx_eq : x = .c := by cases x <;> first | rfl | cases hx
    subst hx_eq
    have hval : (smExtHom k l).toFunR ⟨[.c], .int hx⟩ =
        if h : 1 ≤ n then .cs ⟨1, by omega⟩ else .dead :=
      smExtHom_int k l hx
    refine ⟨fun r => ?_, fun r => ?_⟩
    · rw [hval]
      by_cases h1 : 1 ≤ n
      · simp only [h1, ↓reduceDIte, SMElem.cs.injEq]
        constructor
        · intro hr; rw [← congrArg Fin.val hr]; rfl
        · intro h; have := congrArg List.length h
          simp only [List.length_singleton, List.length_replicate] at this
          exact Fin.ext this
      · simp only [h1, ↓reduceDIte, reduceCtorEq, false_iff]
        intro h; have := congrArg List.length h; simp at this
        have := r.isLt; omega
    · rw [hval]
      constructor
      · intro h; split_ifs at h
      · rintro ⟨bs, hbs, h⟩
        have hmem_a : SMAlphabet.a ∈ List.replicate r.val .c ++ smPairWord k l bs := by
          cases bs with
          | nil => exact absurd rfl hbs
          | cons b rest =>
            simp only [smPairWord_eq, List.flatMap_cons, List.mem_append]
            right; left; left; cases b <;> simp [smLeftBlock_eq]
        rw [← h] at hmem_a; simp at hmem_a
  | @wrap a' b u ha hb hu ih =>
    have ha_eq : a' = .a := by cases a' <;> first | rfl | cases ha
    subst ha_eq
    have hb_cases : b = .b1 ∨ b = .b2 := by
      cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hb
    have hwrap : (⟨[.a] ++ u ++ [b], .wrap ha hb hu⟩ : WellMatchedWord smVPAlphabet) =
        (Context.ofCallRet ha hb).apply ⟨u, hu⟩ :=
      WellMatchedWord.ext (Context.ofCallRet_apply ha hb ⟨u, hu⟩).symm
    have hev : (smExtHom k l).toFunR ⟨[.a] ++ u ++ [b], .wrap ha hb hu⟩ =
        ((smExtHom k l).toFunO (Context.ofCallRet ha hb)).1 ((smExtHom k l).toFunR ⟨u, hu⟩) := by
      rw [hwrap, ← (smExtHom k l).map_apply]
    have hop : ((smExtHom k l).toFunO (Context.ofCallRet ha hb)).1 =
        opSM n ⟨if b = .b1 then k - 1 else l - 1,
          by cases b <;> dsimp only [n] <;> simp <;> omega⟩ := by
      rcases hb_cases with rfl | rfl
      · rw [smExtHom_callRet_b1 k l ha hb]
        simp only [↓reduceIte]
        congr 1; exact Fin.ext (by dsimp only [n]; omega)
      · rw [smExtHom_callRet_b2 k l ha hb]
        simp only [reduceCtorEq, ↓reduceIte]
        congr 1; exact Fin.ext (by dsimp only [n]; omega)
    let m : Fin (n + 1) :=
      ⟨if b = .b1 then k - 1 else l - 1,
        by cases b <;> dsimp only [n] <;> simp <;> omega⟩
    have hev' : (smExtHom k l).toFunR ⟨[.a] ++ u ++ [b], .wrap ha hb hu⟩ =
        opSM n m ((smExtHom k l).toFunR ⟨u, hu⟩) := by rw [hev, hop]
    refine ⟨fun r => ?_, fun r => ?_⟩
    · rw [hev']
      constructor
      · intro h; cases hx : (smExtHom k l).toFunR ⟨u, hu⟩ <;> simp [opSM, hx] at h
        all_goals split_ifs at h
      · intro h
        have hmem : SMAlphabet.a ∈ List.replicate r.val .c := by rw [← h]; simp
        exact absurd (List.mem_replicate.mp hmem).2 (by decide)
    · rw [hev']
      constructor
      · intro h
        have hr0 : r = 0 := by
          cases hx : (smExtHom k l).toFunR ⟨u, hu⟩ with
          | dead => simp [opSM, hx] at h
          | cs s =>
            simp only [opSM, hx] at h
            by_cases hsm : s = m
            · simp only [hsm, ↓reduceIte, SMElem.csPair.injEq] at h
              exact Fin.ext (congrArg Fin.val h.symm)
            · simp [hsm] at h
          | csPair s =>
            simp only [opSM, hx] at h
            by_cases hsm : s = m
            · simp only [hsm, ↓reduceIte, SMElem.csPair.injEq] at h
              exact Fin.ext (congrArg Fin.val h.symm)
            · simp [hsm] at h
        subst hr0
        have hu_m : (smExtHom k l).toFunR ⟨u, hu⟩ = .cs m ∨
            (smExtHom k l).toFunR ⟨u, hu⟩ = .csPair m := by
          cases hx : (smExtHom k l).toFunR ⟨u, hu⟩ with
          | dead => simp [opSM, hx] at h
          | cs s =>
            simp only [opSM, hx] at h
            by_cases hsm : s = m
            · exact Or.inl (congrArg SMElem.cs hsm)
            · simp [hsm] at h
          | csPair s =>
            simp only [opSM, hx] at h
            by_cases hsm : s = m
            · exact Or.inr (congrArg SMElem.csPair hsm)
            · simp [hsm] at h
        have hu_form : ∃ bs : List Bool, u = List.replicate m.val .c ++ smPairWord k l bs := by
          rcases hu_m with hcs | hcp
          · exact ⟨[], by simpa [smPairWord_eq] using (ih.1 m).mp hcs⟩
          · obtain ⟨bs, _, hbs⟩ := (ih.2 m).mp hcp
            exact ⟨bs, hbs⟩
        obtain ⟨bs, hbs⟩ := hu_form
        rcases hb_cases with rfl | rfl
        · refine ⟨true :: bs, by simp, ?_⟩
          simp only [smPairWord_eq, List.flatMap_cons,
            ↓reduceIte, smLeftBlock_eq, List.reverse_cons, List.map_append, List.map_singleton,
            hbs, m]
          simp [List.append_assoc]
        · refine ⟨false :: bs, by simp, ?_⟩
          simp only [smPairWord_eq, List.flatMap_cons,
            Bool.false_eq_true, ↓reduceIte, smLeftBlock_eq, List.reverse_cons, List.map_append,
            List.map_singleton, hbs, m]
          simp [List.append_assoc]
      · rintro ⟨bs, hbs, h⟩
        have hr0 : r = ⟨0, Nat.zero_lt_succ n⟩ := by
          cases hr_val : r.val with
          | zero => exact Fin.ext hr_val
          | succ r' =>
            have h0 := congrArg (fun l : List SMAlphabet => l[0]?) h
            simp [hr_val, List.replicate_succ] at h0
        subst hr0
        cases bs with
        | nil => exact absurd rfl hbs
        | cons bit rest =>
          simp only [List.replicate_zero, List.nil_append, smPairWord_eq, List.flatMap_cons,
            List.reverse_cons, List.map_append, List.map_singleton] at h
          have h' : ([SMAlphabet.a] ++ u) ++ [b] =
              ((if bit then smLeftBlock k else smLeftBlock l) ++
                (rest.flatMap fun b => if b then smLeftBlock k else smLeftBlock l) ++
                rest.reverse.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2) ++
              [if bit then SMAlphabet.b1 else SMAlphabet.b2] := by
            simpa [List.append_assoc] using h
          have hbit_eq : b = (if bit then SMAlphabet.b1 else SMAlphabet.b2) :=
            (List.cons.inj (List.append_inj_right' h' rfl)).1
          have hstripR : [SMAlphabet.a] ++ u = (if bit then smLeftBlock k else smLeftBlock l) ++
              (rest.flatMap fun b => if b then smLeftBlock k else smLeftBlock l) ++
              rest.reverse.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2 :=
            List.append_inj_left' h' rfl
          have hu_eq : u = List.replicate m.val .c ++ smPairWord k l rest := by
            cases bit
            · have hb2 : b = .b2 := by simpa using hbit_eq
              simp only [Bool.false_eq_true, ↓reduceIte] at hstripR
              change [SMAlphabet.a] ++ u =
                (SMAlphabet.a :: List.replicate (l - 1) .c) ++
                  (rest.flatMap fun b => if b then smLeftBlock k else smLeftBlock l) ++
                  rest.reverse.map (fun b => if b then SMAlphabet.b1 else SMAlphabet.b2) at hstripR
              simp only [List.cons_append, List.cons.injEq, true_and] at hstripR
              simpa [m, hb2, smPairWord_eq, List.append_assoc] using hstripR
            · have hb1 : b = .b1 := by simpa using hbit_eq
              simp only [↓reduceIte] at hstripR
              change [SMAlphabet.a] ++ u =
                (SMAlphabet.a :: List.replicate (k - 1) .c) ++
                  (rest.flatMap fun b => if b then smLeftBlock k else smLeftBlock l) ++
                  rest.reverse.map (fun b => if b then SMAlphabet.b1 else SMAlphabet.b2) at hstripR
              simp only [List.cons_append, List.cons.injEq, true_and] at hstripR
              simpa [m, hb1, smPairWord_eq, List.append_assoc] using hstripR
          cases rest with
          | nil =>
            have hcs : (smExtHom k l).toFunR ⟨u, hu⟩ = .cs m :=
              (ih.1 m).mpr (by simpa [smPairWord_eq] using hu_eq)
            rw [hcs]; simp [opSM]
          | cons b' rest' =>
            have hcp : (smExtHom k l).toFunR ⟨u, hu⟩ = .csPair m :=
              (ih.2 m).mpr ⟨b' :: rest', by simp, hu_eq⟩
            rw [hcp]; simp [opSM]
  | @append u v hu hv ihu ihv =>
    have hmul : (smExtHom k l).toFunR ⟨u ++ v, .append hu hv⟩ =
        (smExtHom k l).toFunR ⟨u, hu⟩ * (smExtHom k l).toFunR ⟨v, hv⟩ :=
      (smExtHom k l).toFunR.map_mul ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨fun r => ?_, fun r => ?_⟩
    · rw [hmul]
      constructor
      · intro h
        cases hxu : (smExtHom k l).toFunR ⟨u, hu⟩ with
        | dead => rw [hxu] at h; cases h
        | csPair r₁ =>
          rw [hxu] at h
          cases hxv : (smExtHom k l).toFunR ⟨v, hv⟩ <;> rw [hxv] at h
          · change (if _ then SMElem.csPair r₁ else SMElem.dead) = .cs r at h
            split_ifs at h
          · cases h
          · cases h
        | cs r₁ =>
          rw [hxu] at h
          cases hxv : (smExtHom k l).toFunR ⟨v, hv⟩ with
          | dead => rw [hxv] at h; cases h
          | csPair r₂ =>
            rw [hxv] at h
            change (if h' : r₁.val + r₂.val ≤ n then SMElem.csPair _ else SMElem.dead) =
              SMElem.cs r at h
            split_ifs at h
          | cs r₂ =>
            rw [hxv] at h
            change (if h' : r₁.val + r₂.val ≤ n then SMElem.cs ⟨r₁.val + r₂.val, _⟩
              else SMElem.dead) = SMElem.cs r at h
            by_cases hle : r₁.val + r₂.val ≤ n
            · simp only [hle, ↓reduceDIte, SMElem.cs.injEq] at h
              have hval : r₁.val + r₂.val = r.val := congrArg Fin.val h
              rw [(ihu.1 r₁).mp hxu, (ihv.1 r₂).mp hxv, ← List.replicate_add, hval]
            · simp [hle] at h
      · intro h
        have hu_c : u = List.replicate u.length .c := by
          have h1 := congrArg (List.take u.length) h
          rw [List.take_left, List.take_replicate] at h1
          have hlen := congrArg List.length h
          simp only [List.length_append, List.length_replicate] at hlen
          rw [min_eq_left (by omega)] at h1; exact h1
        have hv_c : v = List.replicate v.length .c := by
          have h1 := congrArg (List.drop u.length) h
          rw [List.drop_left, List.drop_replicate] at h1
          have hlen := congrArg List.length h
          simp only [List.length_append, List.length_replicate] at hlen
          rw [show r.val - u.length = v.length by omega] at h1; exact h1
        have hlen := congrArg List.length h
        simp only [List.length_append, List.length_replicate] at hlen
        have hu_le : u.length ≤ n := by have := r.isLt; omega
        have hv_le : v.length ≤ n := by have := r.isLt; omega
        rw [(ihu.1 ⟨u.length, by omega⟩).mpr hu_c, (ihv.1 ⟨v.length, by omega⟩).mpr hv_c]
        change (if h' : u.length + v.length ≤ n then SMElem.cs ⟨u.length + v.length, _⟩
          else SMElem.dead) = SMElem.cs r
        have hle : u.length + v.length ≤ n := by have := r.isLt; omega
        simp only [hle, ↓reduceDIte, SMElem.cs.injEq]
        exact Fin.ext hlen
    · rw [hmul]
      constructor
      · intro h
        cases hxu : (smExtHom k l).toFunR ⟨u, hu⟩ with
        | dead => rw [hxu] at h; cases h
        | cs r₁ =>
          rw [hxu] at h
          cases hxv : (smExtHom k l).toFunR ⟨v, hv⟩ with
          | dead => rw [hxv] at h; cases h
          | cs r₂ =>
            rw [hxv] at h
            change (if h' : r₁.val + r₂.val ≤ n then SMElem.cs _ else SMElem.dead) =
              SMElem.csPair r at h
            split_ifs at h
          | csPair r₂ =>
            rw [hxv] at h
            change (if h' : r₁.val + r₂.val ≤ n then SMElem.csPair ⟨r₁.val + r₂.val, _⟩
              else SMElem.dead) = SMElem.csPair r at h
            by_cases hle : r₁.val + r₂.val ≤ n
            · simp only [hle, ↓reduceDIte, SMElem.csPair.injEq] at h
              have hval : r₁.val + r₂.val = r.val := congrArg Fin.val h
              obtain ⟨bs, hbs, hv_eq⟩ := (ihv.2 r₂).mp hxv
              refine ⟨bs, hbs, ?_⟩
              rw [(ihu.1 r₁).mp hxu, hv_eq, ← List.append_assoc, ← List.replicate_add, hval]
            · simp [hle] at h
        | csPair r₁ =>
          rw [hxu] at h
          cases hxv : (smExtHom k l).toFunR ⟨v, hv⟩ with
          | dead => rw [hxv] at h; cases h
          | csPair r₂ => rw [hxv] at h; cases h
          | cs r₂ =>
            rw [hxv] at h
            change (if r₂.val = 0 then SMElem.csPair r₁ else SMElem.dead) = SMElem.csPair r at h
            by_cases hr2 : r₂.val = 0
            · simp only [hr2, ↓reduceIte, SMElem.csPair.injEq] at h
              subst h
              obtain ⟨bs, hbs, hu_eq⟩ := (ihu.2 r₁).mp hxu
              have hv0 : v = [] := by
                have := (ihv.1 r₂).mp hxv; rw [hr2] at this; exact this
              exact ⟨bs, hbs, by simp [hu_eq, hv0]⟩
            · simp [hr2] at h
      · rintro ⟨bs, hbs, heq⟩
        rcases smPairWord_wellMatched_split hk hl hbs hu hv heq with
          ⟨r₁, hr₁, hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
        · have hr₁_lt : r₁ < n + 1 := by have := r.isLt; omega
          have hr₂_lt : r.val - r₁ < n + 1 := by have := r.isLt; omega
          rw [(ihu.1 ⟨r₁, hr₁_lt⟩).mpr hu_eq,
            (ihv.2 ⟨r.val - r₁, hr₂_lt⟩).mpr ⟨bs, hbs, hv_eq⟩]
          change (if h' : r₁ + (r.val - r₁) ≤ n then SMElem.csPair ⟨r₁ + (r.val - r₁), _⟩
            else SMElem.dead) = SMElem.csPair r
          have hle : r₁ + (r.val - r₁) ≤ n := by have := r.isLt; omega
          simp only [hle, ↓reduceDIte, SMElem.csPair.injEq]
          exact Fin.ext (by dsimp only; omega)
        · rw [(ihu.2 r).mpr ⟨bs, hbs, hu_eq⟩, (ihv.1 ⟨0, Nat.zero_lt_succ n⟩).mpr hv_eq]
          change (if (0 : ℕ) = 0 then SMElem.csPair r else SMElem.dead) = SMElem.csPair r
          simp

/-- `smExtAlgebra k l` recognizes `smLang k l` via `smExtHom k l` with accepting set
`{cs 0, csPair 0}`. -/
theorem smExtHom_recognizes {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    RecognizesVia (smExtAlgebra k l) (smExtHom k l) (smLang k l) := by
  refine ⟨fun _ hw => smLang_wellMatched hw,
    { .cs ⟨0, Nat.zero_lt_succ _⟩, .csPair ⟨0, Nat.zero_lt_succ _⟩ }, fun w => ?_⟩
  have hev := smExtHom_eval_iff hk hl w.prop
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, smLang_mem_iff]
  rw [hev.1 ⟨0, Nat.zero_lt_succ _⟩, hev.2 ⟨0, Nat.zero_lt_succ _⟩]
  simp only [List.replicate_zero, List.nil_append]
  constructor
  · rintro ⟨bs, hbs⟩
    cases bs with
    | nil => left; simpa [smPairWord_eq] using hbs
    | cons b rest => right; exact ⟨b :: rest, by simp, hbs⟩
  · rintro (h0 | ⟨bs, _, hbs⟩)
    · exact ⟨[], by simpa [smPairWord_eq] using h0⟩
    · exact ⟨bs, hbs⟩

/-- For all `k, l > 0`, `smLang k l` is a visibly pushdown language. -/
theorem smLang_isVPL {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    IsVPL smVPAlphabet (smLang k l) :=
  isVPL_iff_recognizedByFiniteExtAlgebra.mpr
    ⟨SMElem (max k l - 1), inferInstance, inferInstance, inferInstance,
      smExtAlgebra k l, smExtHom k l, smExtHom_recognizes hk hl⟩

/-- Aperiodicity invariant on `Function.End (SMElem n)`: every operator preserves `dead` and is
either the identity, strictly rank-increasing on non-`dead` elements, or rank-1 modulo `dead`. -/
private def IsSMOp {n : ℕ} (f : Function.End (SMElem n)) : Prop :=
  f .dead = .dead ∧
  (f = 1 ∨
   (∀ x : SMElem n, x ≠ .dead → SMElem.rank x < SMElem.rank (f x)) ∨
   (∃ y : SMElem n, ∀ x : SMElem n, f x = y ∨ f x = .dead))

private theorem isSMOp_mul {n : ℕ} {f g : Function.End (SMElem n)}
    (hf : IsSMOp f) (hg : IsSMOp g) : IsSMOp (f * g) := by
  refine ⟨by change f (g .dead) = .dead; rw [hg.1, hf.1], ?_⟩
  rcases hf.2 with rfl | hfr | ⟨y, hy⟩
  · simpa using hg.2
  · rcases hg.2 with rfl | hgr | ⟨y, hy⟩
    · exact Or.inr (Or.inl hfr)
    · right; left
      intro x hx
      by_cases hgx : g x = .dead
      · change SMElem.rank x < SMElem.rank (f (g x))
        rw [hgx, hf.1]; exact SMElem.rank_lt_dead hx
      · exact lt_trans (hgr x hx) (hfr (g x) hgx)
    · right; right
      refine ⟨f y, fun x => ?_⟩
      rcases hy x with h | h
      · left; change f (g x) = f y; rw [h]
      · right; change f (g x) = .dead; rw [h, hf.1]
  · right; right
    exact ⟨y, fun x => hy (g x)⟩

private theorem isSMOp_mem {k l : ℕ} (e : (smExtAlgebra k l).O) : IsSMOp e.1 := by
  refine Submonoid.closure_induction (motive := fun f _ => IsSMOp f) ?_ ?_ ?_ e.2
  · rintro f ((⟨r, rfl⟩ | ⟨r, rfl⟩) | (rfl | rfl))
    · -- `leftMul r`
      cases r with
      | dead => exact ⟨rfl, Or.inr (Or.inr ⟨.dead, fun _ => Or.inr rfl⟩)⟩
      | csPair s =>
        refine ⟨rfl, Or.inr (Or.inr ⟨.csPair s, fun x => ?_⟩)⟩
        cases x with
        | cs t =>
          change (if t.val = 0 then SMElem.csPair s else SMElem.dead) = SMElem.csPair s ∨
            (if t.val = 0 then SMElem.csPair s else SMElem.dead) = SMElem.dead
          split_ifs <;> simp
        | csPair _ => right; rfl
        | dead => right; rfl
      | cs s =>
        by_cases hs : s.val = 0
        · have hs0 : s = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hs
          subst hs0
          refine ⟨rfl, Or.inl (funext fun x => one_mul x)⟩
        · refine ⟨rfl, Or.inr (Or.inl fun x hx => ?_)⟩
          cases x with
          | dead => exact absurd rfl hx
          | cs t =>
            change SMElem.rank (.cs t) < SMElem.rank (if h : s.val + t.val ≤ _ then _ else .dead)
            split_ifs <;> simp only [SMElem.rank] <;> omega
          | csPair t =>
            change SMElem.rank (.csPair t) <
              SMElem.rank (if h : s.val + t.val ≤ _ then _ else .dead)
            split_ifs <;> simp only [SMElem.rank] <;> omega
    · -- `rightMul r`
      cases r with
      | dead => exact ⟨rfl, Or.inr (Or.inr ⟨.dead, fun x => by cases x <;> right <;> rfl⟩)⟩
      | csPair s =>
        refine ⟨rfl, Or.inr (Or.inl fun x hx => ?_)⟩
        cases x with
        | dead => exact absurd rfl hx
        | cs t =>
          change SMElem.rank (.cs t) < SMElem.rank (if h : t.val + s.val ≤ _ then _ else .dead)
          split_ifs <;> simp only [SMElem.rank] <;> omega
        | csPair t =>
          change SMElem.rank (.csPair t) < SMElem.rank .dead
          exact SMElem.rank_lt_dead (by simp)
      | cs s =>
        by_cases hs : s.val = 0
        · have hs0 : s = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hs
          subst hs0
          refine ⟨rfl, Or.inl (funext fun x => mul_one x)⟩
        · refine ⟨rfl, Or.inr (Or.inl fun x hx => ?_)⟩
          cases x with
          | dead => exact absurd rfl hx
          | cs t =>
            change SMElem.rank (.cs t) < SMElem.rank (if h : t.val + s.val ≤ _ then _ else .dead)
            split_ifs <;> simp only [SMElem.rank] <;> omega
          | csPair t =>
            change SMElem.rank (.csPair t) < SMElem.rank (if s.val = 0 then _ else .dead)
            simp only [hs, ↓reduceIte]
            exact SMElem.rank_lt_dead (by simp)
    · -- `opSM (k - 1)`
      refine ⟨rfl, Or.inr (Or.inr ⟨.csPair ⟨0, Nat.zero_lt_succ _⟩, fun x => ?_⟩)⟩
      cases x with
      | dead => right; rfl
      | cs _ => simp only [opSM]; split_ifs <;> simp
      | csPair _ => simp only [opSM]; split_ifs <;> simp
    · -- `opSM (l - 1)`
      refine ⟨rfl, Or.inr (Or.inr ⟨.csPair ⟨0, Nat.zero_lt_succ _⟩, fun x => ?_⟩)⟩
      cases x with
      | dead => right; rfl
      | cs _ => simp only [opSM]; split_ifs <;> simp
      | csPair _ => simp only [opSM]; split_ifs <;> simp
  · exact ⟨rfl, Or.inl rfl⟩
  · intro _ _ _ _ hf hg; exact isSMOp_mul hf hg

/-- The context monoid `(smExtAlgebra k l).O` is aperiodic for all `k, l : ℕ`. -/
theorem smExtAlgebra_isAperiodic (k l : ℕ) : IsAperiodicMonoid (smExtAlgebra k l).O := by
  let n := max k l - 1
  refine ⟨2 * n + 2, fun e => ?_⟩
  let f : SMElem n → SMElem n := e.1
  have hf_dead : f .dead = .dead := (isSMOp_mem e).1
  have hpow_app : ∀ (m : ℕ) (x : SMElem n), (e ^ m).1 x = f^[m] x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ, Function.iterate_succ_apply]
      exact ih (f x)
  rcases (isSMOp_mem e).2 with h1 | hrank | ⟨y, hy⟩
  · have he1 : e = 1 := Subtype.ext h1
    simp [he1]
  · apply Subtype.ext; funext x
    have hstep : ∀ (m : ℕ) (z : SMElem n),
        f^[m] z = .dead ∨ SMElem.rank z + m ≤ SMElem.rank (f^[m] z) := by
      intro m
      induction m with
      | zero => intro z; right; simp
      | succ m ih =>
        intro z
        rw [Function.iterate_succ_apply']
        rcases ih z with hd | hle
        · left; rw [hd, hf_dead]
        · by_cases hne : f^[m] z = .dead
          · left; rw [hne, hf_dead]
          · right
            have hlt : SMElem.rank (f^[m] z) < SMElem.rank (f (f^[m] z)) := hrank _ hne
            omega
    have hdead : f^[2 * n + 2] x = .dead := by
      rcases hstep (2 * n + 2) x with hd | hle
      · exact hd
      · by_contra hne
        have := SMElem.rank_lt_dead hne
        omega
    rw [hpow_app, hpow_app, Function.iterate_succ_apply', hdead, hf_dead]
  · have hstab2 : e ^ 3 = e ^ 2 := by
      apply Subtype.ext; funext x
      rw [hpow_app, hpow_app]
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
      rcases hy x with hx | hx
      · change f (f (f x)) = f (f x)
        rw [show f x = y from hx]
        rcases hy y with hyy | hyd
        · rw [show f y = y from hyy, show f y = y from hyy]
        · rw [show f y = .dead from hyd, hf_dead]
      · change f (f (f x)) = f (f x)
        rw [show f x = .dead from hx, hf_dead, hf_dead]
    have hge : ∀ d : ℕ, e ^ (2 + d + 1) = e ^ (2 + d) := by
      intro d
      induction d with
      | zero => exact hstab2
      | succ d ih =>
        rw [show 2 + (d + 1) + 1 = (2 + d + 1) + 1 by omega, pow_succ, ih, ← pow_succ,
          show 2 + d + 1 = 2 + (d + 1) by omega]
    simpa [Nat.add_comm] using hge (2 * n)

/-- Aperiodicity of context monoids passes downward through $\mathrm{Ext}$-algebra division. -/
private theorem isAperiodicMonoid_of_divides_extAlgebra {R S : Type*} [Monoid R] [Monoid S]
    {E₁ : ExtAlgebra R} {E₂ : ExtAlgebra S}
    (hdiv : Divides E₁ E₂) (hap : IsAperiodicMonoid E₂.O) :
    IsAperiodicMonoid E₁.O := by
  obtain ⟨K, g, _, hsurjO⟩ := hdiv
  obtain ⟨m, hm⟩ := hap
  refine ⟨m, fun e₁ => ?_⟩
  obtain ⟨eK, rfl⟩ := hsurjO e₁
  obtain ⟨e₂, he₂⟩ := eK.2
  have hm2 := hm e₂.1
  have hK : eK ^ (m + 1) = eK ^ m := by
    apply Subtype.ext; funext x
    have hpow : ∀ (t : ℕ) (z : K.carrierR), ((eK ^ t).1 z).1 = (e₂.1 ^ t).1 z.1 := by
      intro t
      induction t with
      | zero => intro z; rfl
      | succ t iht =>
        intro z
        change ((eK ^ t).1 (eK.1 z)).1 = (e₂.1 ^ t).1 (e₂.1.1 z.1)
        rw [iht]
        rw [← he₂]; rfl
    exact Subtype.ext (by
      rw [hpow (m + 1) x, hpow m x]
      exact congrArg (fun f : E₂.O => f.1 x.1) hm2)
  rw [← map_pow, ← map_pow, hK]

/-- For all `k, l > 0`, `smLang k l` is quasi-aperiodic. -/
theorem smLang_quasiAperiodic {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    IsQuasiAperiodicVPL smVPAlphabet (smLang k l) := by
  have hdiv : Divides (syntacticExtAlgebra smVPAlphabet (smLang k l)) (smExtAlgebra k l) :=
    (recognizes_iff_syntactic_divides
      (fun _ hw => smLang_wellMatched hw)).mp
      ⟨smExtHom k l, smExtHom_recognizes hk hl⟩
  have hap := isAperiodicMonoid_of_divides_extAlgebra hdiv (smExtAlgebra_isAperiodic k l)
  have := (finite_syntacticR_of_isVPL (smLang_isVPL hk hl)).2
  have hno := (isAperiodicMonoid_iff_no_nontrivial_group
    (M := (syntacticExtAlgebra smVPAlphabet (smLang k l)).O)).mp hap
  intro p q G _ hG
  exact hno G hG

/-- For all `k, l > 0`, `smLang k l` is quasi-counterfree. -/
theorem smLang_quasiCounterfree {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    QuasiCounterfree smVPAlphabet (smLang k l) :=
  (quasiCounterfree_iff_isQuasiAperiodicVPL (smLang_isVPL hk hl)).mpr
    (smLang_quasiAperiodic hk hl)

/-- Exact characterization of `(smGrammar k l).contexts`: a context `(u, v)` is derived by
`S ⇒* u S v` iff there exists `bs : List Bool` with `u = bs.flatMap ...` and
`v = bs.reverse.map ...`. -/
theorem smGrammar_contexts_iff (k l : ℕ) (c : Context smVPAlphabet) :
    c ∈ (smGrammar k l).contexts ↔
      ∃ bs : List Bool,
        c.left = bs.flatMap (fun b => if b then smLeftBlock k else smLeftBlock l) ∧
        c.right = bs.reverse.map (fun b => if b then SMAlphabet.b1 else SMAlphabet.b2) := by
  constructor
  · intro hc
    have hinv : ∀ s : List (Symbol SMAlphabet Unit),
        (smGrammar k l).cfg.Derives [.nonterminal ()] s →
        ∀ u v : List SMAlphabet,
          s = u.map Symbol.terminal ++ [.nonterminal ()] ++ v.map Symbol.terminal →
          ∃ bs : List Bool,
            u = bs.flatMap (fun b => if b then smLeftBlock k else smLeftBlock l) ∧
            v = bs.reverse.map (fun b => if b then SMAlphabet.b1 else SMAlphabet.b2) := by
      intro s hds
      let G : ContextFreeGrammar SMAlphabet :=
        { NT := Unit, initial := (), rules := (smGrammar k l).cfg.rules }
      change G.Derives [Symbol.nonterminal ()] s at hds
      dsimp only [G] at hds
      induction hds with
      | refl =>
        intro u v h
        have hu : u = [] := by cases u with | nil => rfl | cons _ _ => cases h
        subst hu
        simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
          true_and] at h
        have hv : v = [] := by cases v with | nil => rfl | cons _ _ => cases h
        subst hv
        exact ⟨[], rfl, rfl⟩
      | @tail s₁ s₂ hdb hstep ih =>
        intro u v hs₂
        obtain ⟨r, hr, hrw⟩ := hstep
        rw [ContextFreeRule.rewrites_iff] at hrw
        obtain ⟨p, q, hpq, hcq⟩ := hrw
        let isNT : Symbol SMAlphabet Unit → Bool
          | .nonterminal _ => true
          | .terminal _ => false
        have hlen_nt : ∀ l' : List (Symbol SMAlphabet Unit),
            (smGrammar k l).cfg.Derives [.nonterminal ()] l' → (l'.filter isNT).length ≤ 1 := by
          intro l' h'
          change G.Derives [Symbol.nonterminal ()] l' at h'
          dsimp only [G] at h'
          induction h' with
          | refl => simp [isNT]
          | tail _ hst ih' =>
            obtain ⟨r', hr', hrw'⟩ := hst
            rw [ContextFreeRule.rewrites_iff] at hrw'
            obtain ⟨p', q', rfl, rfl⟩ := hrw'
            have hnt1 : isNT (Symbol.nonterminal r'.input) = true := rfl
            simp only [List.filter_append, List.length_append, List.filter_cons, hnt1, ↓reduceIte,
              List.filter_nil, List.length_cons, List.length_nil] at ih' ⊢
            have hr'c : (r'.output.filter isNT).length ≤ 1 := by
              rcases (smGrammar_mem_rules_iff k l r').mp hr' with rfl | rfl | rfl <;> simp [isNT]
            omega
        have hr_cases : r = ⟨(), []⟩ ∨
            r = ⟨(), (smLeftBlock k).map Symbol.terminal ++ [.nonterminal ()] ++
              [.terminal SMAlphabet.b1]⟩ ∨
            r = ⟨(), (smLeftBlock l).map Symbol.terminal ++ [.nonterminal ()] ++
              [.terminal SMAlphabet.b2]⟩ := by
          simpa [smLeftBlock_eq] using (smGrammar_mem_rules_iff k l r).mp hr
        have hlift : ∀ l' : List (Symbol SMAlphabet Unit),
            (∀ sym ∈ l', ∃ ch, sym = .terminal ch) →
            ∃ z : List SMAlphabet, l' = z.map .terminal := by
          intro l'
          induction l' with
          | nil => intro _; exact ⟨[], rfl⟩
          | cons sym rest ihr =>
            intro hall
            obtain ⟨ch, rfl⟩ := hall sym List.mem_cons_self
            obtain ⟨z, hz⟩ := ihr fun z' hz' => hall z' (List.mem_cons_of_mem _ hz')
            exact ⟨ch :: z, by simp [hz]⟩
        have hnt_s₁ := hlen_nt s₁ hdb
        rw [hpq] at hnt_s₁
        have hnt_in : isNT (Symbol.nonterminal r.input) = true := rfl
        simp only [List.filter_append, List.filter_cons, hnt_in, ↓reduceIte, List.filter_nil,
          List.length_append, List.length_singleton] at hnt_s₁
        have hp_term : ∀ sym ∈ p, ∃ ch, sym = .terminal ch := fun sym hsym => by
          cases sym with
          | terminal ch => exact ⟨ch, rfl⟩
          | nonterminal _ =>
            have : 0 < (p.filter isNT).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hsym, rfl⟩)
            omega
        have hq_term : ∀ sym ∈ q, ∃ ch, sym = .terminal ch := fun sym hsym => by
          cases sym with
          | terminal ch => exact ⟨ch, rfl⟩
          | nonterminal _ =>
            have : 0 < (q.filter isNT).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hsym, rfl⟩)
            omega
        obtain ⟨u₀, rfl⟩ := hlift p hp_term
        obtain ⟨v₀, rfl⟩ := hlift q hq_term
        obtain ⟨bs, hu₀, hv₀⟩ := ih u₀ v₀ hpq
        rcases hr_cases with rfl | rfl | rfl
        · exfalso
          have hmem : Symbol.nonterminal () ∈
              (u₀.map (@Symbol.terminal SMAlphabet Unit) ++ [] ++ v₀.map Symbol.terminal) := by
            rw [← hcq, hs₂]; simp
          simp at hmem
        · have heq : (u₀ ++ smLeftBlock k).map (@Symbol.terminal SMAlphabet Unit) ++
              [.nonterminal ()] ++ ([SMAlphabet.b1] ++ v₀).map Symbol.terminal =
              u.map Symbol.terminal ++ [.nonterminal ()] ++ v.map Symbol.terminal := by
            simpa [List.map_append, List.append_assoc] using hcq.symm.trans hs₂
          have hlen_u : (u₀ ++ smLeftBlock k).length = u.length := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hget := congrArg (fun l' => l'[(u₀ ++ smLeftBlock k).length]?) heq
              rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_map,
                Nat.sub_self, List.singleton_append, List.getElem?_cons_zero,
                List.append_assoc, List.getElem?_append_left (by rw [List.length_map]; exact hlt),
                List.getElem?_map, List.getElem?_eq_getElem hlt] at hget
              cases hget
            · have hget := congrArg (fun l' => l'[u.length]?) heq
              rw [List.append_assoc, List.getElem?_append_left (by rw [List.length_map]; exact hgt),
                List.getElem?_map, List.getElem?_eq_getElem hgt, List.append_assoc,
                List.getElem?_append_right (by simp), List.length_map, Nat.sub_self,
                List.singleton_append, List.getElem?_cons_zero] at hget
              cases hget
          rw [List.append_assoc, List.append_assoc] at heq
          have ⟨h1, h2⟩ := List.append_inj heq (by simp only [List.length_map, hlen_u])
          have hu_eq := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) h1
          have hv_eq := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h)
            (List.cons.inj h2).2
          exact ⟨bs ++ [true], by rw [← hu_eq, hu₀, List.flatMap_append]; simp,
            by rw [← hv_eq, hv₀, List.reverse_append]; simp⟩
        · have heq : (u₀ ++ smLeftBlock l).map (@Symbol.terminal SMAlphabet Unit) ++
              [.nonterminal ()] ++ ([SMAlphabet.b2] ++ v₀).map Symbol.terminal =
              u.map Symbol.terminal ++ [.nonterminal ()] ++ v.map Symbol.terminal := by
            simpa [List.map_append, List.append_assoc] using hcq.symm.trans hs₂
          have hlen_u : (u₀ ++ smLeftBlock l).length = u.length := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hget := congrArg (fun l' => l'[(u₀ ++ smLeftBlock l).length]?) heq
              rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_map,
                Nat.sub_self, List.singleton_append, List.getElem?_cons_zero,
                List.append_assoc, List.getElem?_append_left (by rw [List.length_map]; exact hlt),
                List.getElem?_map, List.getElem?_eq_getElem hlt] at hget
              cases hget
            · have hget := congrArg (fun l' => l'[u.length]?) heq
              rw [List.append_assoc, List.getElem?_append_left (by rw [List.length_map]; exact hgt),
                List.getElem?_map, List.getElem?_eq_getElem hgt, List.append_assoc,
                List.getElem?_append_right (by simp), List.length_map, Nat.sub_self,
                List.singleton_append, List.getElem?_cons_zero] at hget
              cases hget
          rw [List.append_assoc, List.append_assoc] at heq
          have ⟨h1, h2⟩ := List.append_inj heq (by simp only [List.length_map, hlen_u])
          have hu_eq := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) h1
          have hv_eq := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h)
            (List.cons.inj h2).2
          exact ⟨bs ++ [false], by rw [← hu_eq, hu₀, List.flatMap_append]; simp,
            by rw [← hv_eq, hv₀, List.reverse_append]; simp⟩
    exact hinv _ hc c.left c.right rfl
  · rintro ⟨bs, hL, hR⟩
    change (smGrammar k l).cfg.Derives [.nonterminal ()]
      (c.left.map Symbol.terminal ++ [.nonterminal ()] ++ c.right.map Symbol.terminal)
    rw [hL, hR]
    clear hL hR
    let G : ContextFreeGrammar SMAlphabet :=
      { NT := Unit, initial := (), rules := (smGrammar k l).cfg.rules }
    change G.Derives _ _
    dsimp only [G]
    induction bs using List.reverseRecOn with
    | nil => exact Relation.ReflTransGen.refl
    | append_singleton bs b ih =>
      have hstep : (smGrammar k l).cfg.Produces
          ((bs.flatMap fun x => if x then smLeftBlock k else smLeftBlock l).map
              (@Symbol.terminal SMAlphabet Unit) ++
            [.nonterminal ()] ++
            (bs.reverse.map fun x => if x then SMAlphabet.b1 else SMAlphabet.b2).map
              Symbol.terminal)
          (((bs ++ [b]).flatMap fun x =>
              if x then smLeftBlock k else smLeftBlock l).map (@Symbol.terminal SMAlphabet Unit) ++
            [.nonterminal ()] ++
            ((bs ++ [b]).reverse.map fun x =>
              if x then SMAlphabet.b1 else SMAlphabet.b2).map Symbol.terminal) := by
        change G.Produces _ _
        dsimp only [G]
        let p : List (Symbol SMAlphabet Unit) :=
          (bs.flatMap fun x => if x then smLeftBlock k else smLeftBlock l).map Symbol.terminal
        let q : List (Symbol SMAlphabet Unit) :=
          (bs.reverse.map fun x => if x then SMAlphabet.b1 else SMAlphabet.b2).map Symbol.terminal
        cases b
        · refine ⟨⟨(), (smLeftBlock l).map Symbol.terminal ++ [.nonterminal ()] ++
              [.terminal SMAlphabet.b2]⟩,
            (smGrammar_mem_rules_iff k l _).mpr (Or.inr (Or.inr rfl)), ?_⟩
          have heq : (((bs ++ [false]).flatMap fun x =>
                if x then smLeftBlock k else smLeftBlock l).map
                  (@Symbol.terminal SMAlphabet Unit) ++
                [.nonterminal ()] ++ ((bs ++ [false]).reverse.map fun x =>
                  if x then SMAlphabet.b1 else SMAlphabet.b2).map Symbol.terminal) =
              p ++ ((smLeftBlock l).map Symbol.terminal ++ [.nonterminal ()] ++
                [.terminal SMAlphabet.b2]) ++ q := by
            simp [p, q, List.append_assoc]
          exact (@ContextFreeRule.rewrites_iff SMAlphabet Unit _ _ _).mpr ⟨p, q, rfl, heq⟩
        · refine ⟨⟨(), (smLeftBlock k).map Symbol.terminal ++ [.nonterminal ()] ++
              [.terminal SMAlphabet.b1]⟩,
            (smGrammar_mem_rules_iff k l _).mpr (Or.inr (Or.inl rfl)), ?_⟩
          have heq : (((bs ++ [true]).flatMap fun x =>
                if x then smLeftBlock k else smLeftBlock l).map
                  (@Symbol.terminal SMAlphabet Unit) ++
                [.nonterminal ()] ++ ((bs ++ [true]).reverse.map fun x =>
                  if x then SMAlphabet.b1 else SMAlphabet.b2).map Symbol.terminal) =
              p ++ ((smLeftBlock k).map Symbol.terminal ++ [.nonterminal ()] ++
                [.terminal SMAlphabet.b1]) ++ q := by
            simp [p, q, List.append_assoc]
          exact (@ContextFreeRule.rewrites_iff SMAlphabet Unit _ _ _).mpr ⟨p, q, rfl, heq⟩
      exact Relation.ReflTransGen.tail ih hstep

/-- The context set of `smGrammar k l` is weakly length-synchronous for all `k, l > 0`. -/
theorem smGrammar_contexts_wls {k l : ℕ} (_hk : 0 < k) (_hl : 0 < l) :
    IsWeaklyLengthSynchronousSet (smGrammar k l).contexts := by
  intro c₁ hc₁ c₂ hc₂ _ _
  obtain ⟨bs₁, hL₁, hR₁⟩ := (smGrammar_contexts_iff k l c₁).mp hc₁
  obtain ⟨bs₂, hL₂, hR₂⟩ := (smGrammar_contexts_iff k l c₂).mp hc₂
  have hcount_a : ∀ bs : List Bool,
      (bs.flatMap fun b => if b then smLeftBlock k else smLeftBlock l).count SMAlphabet.a =
        bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.flatMap_cons, List.count_append, List.length_cons, ih]
      cases b <;> simp [smLeftBlock_eq, List.count_replicate] <;> omega
  constructor
  · intro hL
    have h1 := congrArg (fun u => u.count SMAlphabet.a) (hL₁.symm.trans (hL.trans hL₂))
    rw [hcount_a bs₁, hcount_a bs₂] at h1
    rw [hR₁, hR₂]; simp [h1]
  · intro hR
    have hmap : bs₁.reverse.map (fun b => if b then SMAlphabet.b1 else SMAlphabet.b2) =
        bs₂.reverse.map (fun b => if b then SMAlphabet.b1 else SMAlphabet.b2) :=
      hR₁.symm.trans (hR.trans hR₂)
    have hinj : Function.Injective (fun b : Bool => if b then SMAlphabet.b1 else SMAlphabet.b2)
      := by
      intro x y h; cases x <;> cases y <;> first | rfl | cases h
    have hrev := List.map_injective_iff.mpr hinj hmap
    have hbs : bs₁ = bs₂ := List.reverse_injective hrev
    rw [hL₁, hL₂, hbs]

/-- The context set of `smGrammar k l` is not length-synchronous whenever `0 < k, 0 < l, k ≠ l`. -/
theorem smGrammar_contexts_not_ls {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hne : k ≠ l) :
    ¬ IsLengthSynchronousSet (smGrammar k l).contexts := by
  intro hls
  have hwm_rep : ∀ m : ℕ, WellMatched smVPAlphabet (List.replicate m SMAlphabet.c) := by
    intro m; induction m with
    | zero => exact .nil
    | succ m ih =>
      rw [List.replicate_succ]; exact .append (@WellMatched.int _ smVPAlphabet .c rfl) ih
  let c₁ : Context smVPAlphabet :=
    ⟨smLeftBlock k, [.b1], by
      simpa [smLeftBlock_eq] using
        @WellMatched.wrap _ smVPAlphabet .a .b1 _ rfl rfl (hwm_rep (k - 1))⟩
  let c₂ : Context smVPAlphabet :=
    ⟨smLeftBlock l, [.b2], by
      simpa [smLeftBlock_eq] using
        @WellMatched.wrap _ smVPAlphabet .a .b2 _ rfl rfl (hwm_rep (l - 1))⟩
  have hc₁ : c₁ ∈ (smGrammar k l).contexts :=
    (smGrammar_contexts_iff k l c₁).mpr ⟨[true], by simp [c₁], by simp [c₁]⟩
  have hc₂ : c₂ ∈ (smGrammar k l).contexts :=
    (smGrammar_contexts_iff k l c₂).mpr ⟨[false], by simp [c₂], by simp [c₂]⟩
  have hhd_rep : ∀ m : ℕ, heightDelta smVPAlphabet (List.replicate m .c) = 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [List.replicate_succ, heightDelta_cons, ih]; rfl
  have hd₁ : 0 < c₁.delta := by
    rw [Context.delta_eq]
    change 0 < heightDelta smVPAlphabet (.a :: List.replicate (k - 1) .c)
    rw [heightDelta_cons, hhd_rep]
    simp [VPAlphabet.letterDelta_eq]
  have hd₂ : 0 < c₂.delta := by
    rw [Context.delta_eq]
    change 0 < heightDelta smVPAlphabet (.a :: List.replicate (l - 1) .c)
    rw [heightDelta_cons, hhd_rep]
    simp [VPAlphabet.letterDelta_eq]
  have heq := hls c₁ hc₁ c₂ hc₂ hd₁ hd₂
  simp only [c₁, c₂, List.length_singleton, mul_one, smLeftBlock_length hk,
    smLeftBlock_length hl] at heq
  exact hne heq

/-- **Example `example SM`** (`longversion.tex:732`): for all positive integers $k \neq l$,
$\mathsf{SM}_{k,l}$ is an intermediate visibly pushdown language. -/
theorem smLang_intermediate {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hne : k ≠ l) :
    IntermediateVPL smVPAlphabet (smLang k l) :=
  ⟨smLang_isVPL hk hl, smLang_quasiCounterfree hk hl,
    smGrammar k l, rfl, smGrammar_contexts_wls hk hl, smGrammar_contexts_not_ls hk hl hne⟩

/-! ### Example `example L2` (`longversion.tex:1374–1484`) and running example -/

/-- The 5-element $\mathrm{Ext}$-algebra $(R, O)$ of Example `example L2` recognizing
$\mathsf{SM}_{1,2}$. -/
@[expose] def sm12ExtAlgebra : ExtAlgebra (SMElem 1) :=
  smExtAlgebra 1 2

/-- Example `example L2` (`longversion.tex:1381`): $|R| = 5$. -/
theorem sm12_card_R : Fintype.card (SMElem 1) = 5 := by
  decide

/-- Example `example L2` (`longversion.tex:1483`): `sm12ExtAlgebra` recognizes $\mathsf{SM}_{1,2}$
via `smExtHom 1 2`. -/
theorem example_L2_recognizes_sm12 :
    RecognizesVia sm12ExtAlgebra (smExtHom 1 2) (smLang 1 2) :=
  smExtHom_recognizes (by omega) (by omega)

/-- Example `example L2` (`longversion.tex:1403–1477`): the 13 explicit operators of $O$ in
`sm12ExtAlgebra` match the paper's list, so $|O| = 13$. -/
theorem sm12_card_O : Nat.card sm12ExtAlgebra.O = 13 := by
  let e0 : SMElem 1 := .cs 0
  let ec : SMElem 1 := .cs 1
  let eab : SMElem 1 := .csPair 0
  let ecab : SMElem 1 := .csPair 1
  let ed : SMElem 1 := .dead
  let f_dead : Function.End (SMElem 1) := leftMul ed
  let f_id : Function.End (SMElem 1) := leftMul e0
  let f_lc : Function.End (SMElem 1) := leftMul ec
  let f_rc : Function.End (SMElem 1) := rightMul ec
  let f_lab : Function.End (SMElem 1) := leftMul eab
  let f_rab : Function.End (SMElem 1) := rightMul eab
  let f_lcab : Function.End (SMElem 1) := leftMul ecab
  let f_ab1 : Function.End (SMElem 1) := opSM 1 0
  let f_ab2 : Function.End (SMElem 1) := opSM 1 1
  let f_cab1 : Function.End (SMElem 1) := leftMul ec * opSM 1 0
  let f_cab2 : Function.End (SMElem 1) := leftMul ec * opSM 1 1
  let f_aab2 : Function.End (SMElem 1) := opSM 1 1 * rightMul eab
  let f_caab2 : Function.End (SMElem 1) := leftMul ec * (opSM 1 1 * rightMul eab)
  let L13 : List (Function.End (SMElem 1)) :=
    [f_dead, f_id, f_lc, f_rc, f_lab, f_rab, f_lcab, f_ab1, f_ab2, f_cab1, f_cab2, f_aab2, f_caab2]
  let eval5 : Function.End (SMElem 1) →
      SMElem 1 × SMElem 1 × SMElem 1 × SMElem 1 × SMElem 1 :=
    fun f => (f e0, f ec, f eab, f ecab, f ed)
  have heval5_inj : Function.Injective eval5 := by
    intro f g h
    funext x
    cases x with
    | dead => exact congrArg (fun t => t.2.2.2.2) h
    | cs i =>
      fin_cases i
      · exact congrArg (fun t => t.1) h
      · exact congrArg (fun t => t.2.1) h
    | csPair i =>
      fin_cases i
      · exact congrArg (fun t => t.2.2.1) h
      · exact congrArg (fun t => t.2.2.2.1) h
  have hmem_O : ∀ f ∈ L13, f ∈ sm12ExtAlgebra.O := by
    intro f hf
    have hL : ∀ r : SMElem 1, leftMul r ∈ sm12ExtAlgebra.O := sm12ExtAlgebra.leftMul_mem
    have hR : ∀ r : SMElem 1, rightMul r ∈ sm12ExtAlgebra.O := sm12ExtAlgebra.rightMul_mem
    have h1 : opSM 1 0 ∈ sm12ExtAlgebra.O :=
      Submonoid.subset_closure (Or.inr (Set.mem_insert _ _))
    have h2 : opSM 1 1 ∈ sm12ExtAlgebra.O :=
      Submonoid.subset_closure (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simp only [L13, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hL ed
    · exact hL e0
    · exact hL ec
    · exact hR ec
    · exact hL eab
    · exact hR eab
    · exact hL ecab
    · exact h1
    · exact h2
    · exact sm12ExtAlgebra.O.mul_mem (hL ec) h1
    · exact sm12ExtAlgebra.O.mul_mem (hL ec) h2
    · exact sm12ExtAlgebra.O.mul_mem h2 (hR eab)
    · exact sm12ExtAlgebra.O.mul_mem (hL ec) (sm12ExtAlgebra.O.mul_mem h2 (hR eab))
  let T : Fin 13 → SMElem 1 × SMElem 1 × SMElem 1 × SMElem 1 × SMElem 1
    | ⟨0, _⟩ => (ed, ed, ed, ed, ed)
    | ⟨1, _⟩ => (e0, ec, eab, ecab, ed)
    | ⟨2, _⟩ => (ec, ed, ecab, ed, ed)
    | ⟨3, _⟩ => (ec, ed, ed, ed, ed)
    | ⟨4, _⟩ => (eab, ed, ed, ed, ed)
    | ⟨5, _⟩ => (eab, ecab, ed, ed, ed)
    | ⟨6, _⟩ => (ecab, ed, ed, ed, ed)
    | ⟨7, _⟩ => (eab, ed, eab, ed, ed)
    | ⟨8, _⟩ => (ed, eab, ed, eab, ed)
    | ⟨9, _⟩ => (ecab, ed, ecab, ed, ed)
    | ⟨10, _⟩ => (ed, ecab, ed, ecab, ed)
    | ⟨11, _⟩ => (ed, eab, ed, ed, ed)
    | ⟨12, _⟩ => (ed, ecab, ed, ed, ed)
  have hL13_eval : ∀ i : Fin 13, eval5 (L13[i.val]'(by simp [L13])) = T i := by
    intro i; fin_cases i <;> rfl
  have hO_sub : ∀ f ∈ sm12ExtAlgebra.O, f ∈ L13 := by
    let apply5 (g : Function.End (SMElem 1))
        (t : SMElem 1 × SMElem 1 × SMElem 1 × SMElem 1 × SMElem 1) :
        SMElem 1 × SMElem 1 × SMElem 1 × SMElem 1 × SMElem 1 :=
      (g t.1, g t.2.1, g t.2.2.1, g t.2.2.2.1, g t.2.2.2.2)
    have hclose : ∀ g : Function.End (SMElem 1),
        (∀ j : Fin 13, ∃ k : Fin 13, apply5 g (T j) = T k) →
        ∀ h ∈ L13, g * h ∈ L13 := by
      intro g hg h hh
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hh
      have hj13 : j < 13 := by simpa [L13] using hj
      obtain ⟨k, hk⟩ := hg ⟨j, hj13⟩
      have heq : g * L13[j] = L13[k.val]'(by simp [L13]) := by
        apply heval5_inj
        change apply5 g (eval5 (L13[j]'hj)) = eval5 (L13[k.val]'(by simp [L13]))
        rw [hL13_eval ⟨j, hj13⟩, hL13_eval k]
        exact hk
      rw [heq]
      exact List.getElem_mem (by simp [L13])
    have hact : ∀ g ∈ sm12ExtAlgebra.O, ∀ h ∈ L13, g * h ∈ L13 := by
      intro g hg
      refine Submonoid.closure_induction (motive := fun g _ => ∀ h ∈ L13, g * h ∈ L13) ?_ ?_ ?_ hg
      · rintro g ((⟨r, rfl⟩ | ⟨r, rfl⟩) | (rfl | rfl))
        · cases r with
          | dead => exact hclose _ (by decide)
          | cs i => fin_cases i <;> exact hclose _ (by decide)
          | csPair i => fin_cases i <;> exact hclose _ (by decide)
        · cases r with
          | dead => exact hclose _ (by decide)
          | cs i => fin_cases i <;> exact hclose _ (by decide)
          | csPair i => fin_cases i <;> exact hclose _ (by decide)
        · exact hclose _ (by decide)
        · exact hclose _ (by decide)
      · intro h hh; simpa using hh
      · intro g₁ g₂ _ _ hg₁ hg₂ h hh
        rw [mul_assoc]; exact hg₁ _ (hg₂ _ hh)
    intro f hf
    have hfid : f_id ∈ L13 := by simp [L13]
    have hmul := hact f hf f_id hfid
    have hf1 : f * f_id = f := by
      have : f_id = 1 := heval5_inj (by decide)
      rw [this, mul_one]
    rwa [hf1] at hmul
  have hT_inj : ∀ i j : Fin 13, T i = T j → i = j := by decide
  let φ : Fin 13 → sm12ExtAlgebra.O := fun i =>
    ⟨L13[i.val]'(by simp [L13]), hmem_O _ (List.getElem_mem _)⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun i j h => hT_inj i j ?_, ?_⟩
    · rw [← hL13_eval i, ← hL13_eval j]
      exact congrArg (fun x : sm12ExtAlgebra.O => eval5 x.1) h
    · rintro ⟨f, hf⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hO_sub f hf)
      exact ⟨⟨i, by simpa [L13] using hi⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Running example (`longversion.tex:2505`): $\mathsf{SM}_{1,2}$ is weakly length-synchronous. -/
theorem sm12_weaklyLengthSynchronous :
    IsWeaklyLengthSynchronousVPL smVPAlphabet (smLang 1 2) :=
  (vertVPGrammar_weaklyLengthSynchronous_iff (smGrammar 1 2)
    (smLang_isVPL (by omega) (by omega))).mpr
    (smGrammar_contexts_wls (by omega) (by omega))

/-- Running example (`longversion.tex:2505`): $\mathsf{SM}_{1,2}$ is not length-synchronous. -/
theorem sm12_not_lengthSynchronous :
    ¬ IsLengthSynchronousVPL smVPAlphabet (smLang 1 2) :=
  fun h => smGrammar_contexts_not_ls (by omega) (by omega) (by omega)
    ((vertVPGrammar_lengthSynchronous_iff (smGrammar 1 2)
      (smLang_isVPL (by omega) (by omega))).mp h)

end Papers.arxiv_2302_13116
