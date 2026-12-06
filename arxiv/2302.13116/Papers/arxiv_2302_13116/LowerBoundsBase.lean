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

public import Papers.arxiv_2302_13116.Effectivity
public import Papers.arxiv_2302_13116.CircuitBenchmarks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Element Languages, Reduction Combinators, and `prop not wls` (Section 5.2, Part 1)

This module formalizes the foundation of Section 5.2 of *"The $\mathsf{AC}^0$-Complexity Of
Visibly Pushdown Languages"* (Göller & Grosshans, `arXiv:2302.13116`):

* Element languages $\varphi_L^{-1}(r)$, $L_e$, and $L_{e \uparrow}$ (`preimageR`, `langOfElem`,
  `langOfElemUp`), and solvability of $\mathrm{Ext}$-algebras (`IsSolvableExtAlgebra`,
  `isSolvableExtAlgebra_iff_O`).
* Boolean-closure and marked-context reduction combinators for `CDReduces`.
* Proposition `prop not wls`: if $L$ is not weakly length-synchronous, then
  $\mathsf{EQ} \le_{\mathrm{cd}} L$, so $L$ is $\mathsf{TC}^0$-hard and $L \notin \mathsf{AC}^0$.

## Main definitions

* `syntacticAccept`, `preimageR`, `langOfElem`, `langOfElemUp`, `IsSolvableExtAlgebra`

## Main results

* `isSolvableExtAlgebra_iff_O`
* `CDReducesBool.of_AC0`, `validEncodingLang_mem_AC0`
* `CDReduces.inter`, `CDReduces.union`, `CDReduces.compl`, `CDReduces.of_markedContextWrap`
* `eqLang_cdReduces_of_not_wls`, `prop_not_wls`
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Element languages and solvable Ext-algebras -/

/-- The syntactic accepting image $\varphi_L(L) \subseteq R_L$. -/
@[expose] def syntacticAccept {α : Type*} (V : VPAlphabet α) (L : Language α) :
    Set (SyntacticR V L) :=
  (syntacticHom V L).toFunR '' { w : WellMatchedWord V | w.val ∈ L }

/-- Horizontal syntactic preimage $\varphi_L^{-1}(r) = \{w \in \Sigma^\triangle \mid
\varphi_L(w) = r\}$. -/
@[expose] def preimageR {α : Type*} (V : VPAlphabet α) (L : Language α) (r : SyntacticR V L) :
    Language α :=
  { w | ∃ hw : WellMatched V w, (syntacticHom V L).toFunR ⟨w, hw⟩ = r }

/-- Vertical context language $L_e = \{u \# v \mid (u, v) \in \mathrm{Con}(\Sigma),\;
\psi_L(\mathrm{ext}_{u,v}) = e\}$. -/
@[expose] def langOfElem {α : Type*} (V : VPAlphabet α) (L : Language α)
    (e : (syntacticExtAlgebra V L).O) : Language (Option α) :=
  { w | ∃ c : Context V,
      w = c.left.map some ++ [none] ++ c.right.map some ∧ (syntacticHom V L).toFunO c = e }

/-- Positive-height-delta vertical context language $L_{e \uparrow}$. -/
@[expose] def langOfElemUp {α : Type*} (V : VPAlphabet α) (L : Language α)
    (e : (syntacticExtAlgebra V L).O) : Language (Option α) :=
  { w | ∃ c : Context V,
      w = c.left.map some ++ [none] ++ c.right.map some ∧
      0 < c.delta ∧ (syntacticHom V L).toFunO c = e }

/-- An $\mathrm{Ext}$-algebra $(R, O)$ is *solvable* if every group contained in $R$ or in $O$ is
solvable (`longversion.tex:3595`). -/
@[expose] def IsSolvableExtAlgebra {R : Type*} [Monoid R] (E : ExtAlgebra R) : Prop :=
  IsSolvableMonoid R ∧ IsSolvableMonoid E.O

/-- Since $r \mapsto \lambda_r$ embeds $R$ into $O$ as a submonoid, an $\mathrm{Ext}$-algebra
$(R, O)$ is solvable iff every group contained in $O$ is solvable (`longversion.tex:3623`). -/
theorem isSolvableExtAlgebra_iff_O {R : Type*} [Monoid R] (E : ExtAlgebra R) :
    IsSolvableExtAlgebra E ↔ IsSolvableMonoid E.O := by
  constructor
  · exact And.right
  · intro hO
    refine ⟨?_, hO⟩
    intro S hS
    have hinj : Function.Injective E.leftMulElem := by
      intro r₁ r₂ h
      have h1 := congrFun (congrArg Subtype.val h) (1 : R)
      simp only [ExtAlgebra.leftMulElem_apply, mul_one] at h1
      exact h1
    let S' : Set E.O := E.leftMulElem '' S
    have hS' : IsGroupSubset S' := by
      obtain ⟨e, heS, hmul, hid, hinv⟩ := hS
      refine ⟨E.leftMulElem e, ⟨e, heS, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact ⟨x * y, hmul x hx y hy, E.leftMulElem_mul x y⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨by rw [← E.leftMulElem_mul, (hid x hx).1],
               by rw [← E.leftMulElem_mul, (hid x hx).2]⟩
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hxy, hyx⟩ := hinv x hx
        exact ⟨E.leftMulElem y, ⟨y, hy, rfl⟩,
          by rw [← E.leftMulElem_mul, hxy], by rw [← E.leftMulElem_mul, hyx]⟩
    have hsolv : Group.IsSolvable (LocalGroup hS') := hO S' hS'
    let φ : LocalGroup hS →* LocalGroup hS' := {
      toFun := fun x => ⟨E.leftMulElem x.val, ⟨x.val, x.mem, rfl⟩⟩
      map_one' := by
        apply LocalGroup.ext
        have hid1 : (1 : LocalGroup hS).val ∈ S := (1 : LocalGroup hS).mem
        have h1 : E.leftMulElem (1 : LocalGroup hS).val * E.leftMulElem (1 : LocalGroup hS).val =
            E.leftMulElem (1 : LocalGroup hS).val := by
          rw [← E.leftMulElem_mul]
          have : (1 : LocalGroup hS) * 1 = 1 := mul_one _
          exact congrArg (fun g : LocalGroup hS => E.leftMulElem g.val) this
        let g1 : LocalGroup hS' := ⟨E.leftMulElem (1 : LocalGroup hS).val, ⟨_, hid1, rfl⟩⟩
        have h2 : g1 * g1 = g1 := LocalGroup.ext h1
        have := mul_left_cancel (h2.trans (mul_one _).symm)
        exact congrArg LocalGroup.val this
      map_mul' := fun x y => LocalGroup.ext (E.leftMulElem_mul x.val y.val)
    }
    have hφ_inj : Function.Injective φ := fun x y h =>
      LocalGroup.ext (hinj (congrArg LocalGroup.val h))
    exact Group.isSolvable_of_isSolvable_injective hφ_inj

/-! ### Boolean closure and reduction combinators for `CDReduces` -/

/-- Any language in $\mathsf{AC}^0$ constant-depth reduces to any oracle language `B`. -/
theorem CDReducesBool.of_AC0 {A B : Language Bool} (hA : A ∈ AC0) : CDReducesBool A B := by
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hA
  refine ⟨d, s, fun _ => 0, hs, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  refine ⟨C.mapOp toUnboundedOracle, fun x => ?_, ?_, ?_, oracleArityAtMost_mapOp C 0,
    noOracleToOraclePath_mapOp C⟩
  · rw [Circuit.eval_mapOp (I := Unbounded.interpretation)]; exact hCc x
  · rw [Circuit.depth_mapOp]; exact hCd
  · rw [Circuit.size_mapOp]; exact hCs

/-- The set of all valid encodings `encodeLang E (⊤ : Language α)` lies in $\mathsf{AC}^0$. -/
theorem validEncodingLang_mem_AC0 {α : Type*} (E : AlphabetEncoding α) :
    encodeLang E (⊤ : Language α) ∈ AC0 := by
  let K := 2 ^ E.width * (E.width + 1) + 1
  refine ConstDepth.mem_iff.2 ⟨4, fun n => n * K + 2, by fun_prop, fun n => ?_⟩
  by_cases hdiv : E.width ∣ n
  · obtain ⟨r, hr⟩ := hdiv
    have hmul : r * E.width = n := by rw [hr, Nat.mul_comm]
    have hr_le : r ≤ n := by have := E.pos; rw [hr]; exact Nat.le_mul_of_pos_left r this
    let C : Circuit Unbounded.signature n 1 :=
      (validEncodingCircuit E r).comp
        (Circuit.wiring Unbounded.signature (fun t => Fin.cast hmul t))
    refine ⟨C, fun x => ?_, ?_, ?_⟩
    · funext o; rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff]
      simp only [C, Circuit.eval_comp, eval_validEncodingCircuit, Language.slice_eq_true_iff,
        mem_encodeLang_iff]
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨List.ofFn w, trivial, List.ext_getElem (by simp [hmul]) fun t ht₁ ht₂ => ?_⟩
        have h1 := congrArg (fun l : List Bool => l[t]?) hw
        simp only [encodeWord_length, List.length_ofFn] at ht₁
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact ht₁),
          List.getElem?_eq_getElem (by rw [encodeWord_length, List.length_ofFn]; exact ht₁)] at h1
        simpa using (Option.some.inj h1).symm
      · rintro ⟨u, _, hu⟩
        have hulen : u.length = r := by
          have := congrArg List.length hu
          simp only [encodeWord_length, List.length_ofFn, ← hmul] at this
          exact Nat.eq_of_mul_eq_mul_right E.pos this
        let w : Fin r → α := fun i => u[i.val]'(by omega)
        refine ⟨w, List.ext_getElem (by simp [hmul]) fun t ht₁ ht₂ => ?_⟩
        have huw : List.ofFn w = u := List.ext_getElem (by simp [hulen]) fun k _ _ => by simp [w]
        have h1 := congrArg (fun l : List Bool => l[t]?) hu
        simp only [List.length_ofFn] at ht₁
        rw [List.getElem?_eq_getElem (by rw [encodeWord_length, hulen]; exact ht₁),
          List.getElem?_eq_getElem (by rw [List.length_ofFn, ← hmul]; exact ht₁)] at h1
        simpa [huw] using (Option.some.inj h1).symm
    · exact (Circuit.depth_comp_le _ _).trans
        (by rw [Circuit.depth_wiring]; exact depth_validEncodingCircuit_le E r)
    · rw [Circuit.size_comp, Circuit.size_wiring, zero_add]
      have h1 := size_validEncodingCircuit_le E r
      have h2 : r * K ≤ n * K := Nat.mul_le_mul_right K hr_le
      dsimp only [K] at h2 ⊢; omega
  · refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, fun x => ?_,
      (Unbounded.depth_constCircuit_le false).trans (by decide),
      by rw [Unbounded.size_constCircuit]; dsimp only; omega⟩
    funext o; rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_constCircuit]
    symm; rw [Bool.eq_false_iff]; intro hmem
    rw [Language.slice_eq_true_iff, mem_encodeLang_iff] at hmem
    obtain ⟨w, _, hw⟩ := hmem
    have hlen : w.length * E.width = n := by
      have := congrArg List.length hw; simpa [encodeWord_length] using this
    exact hdiv ⟨w.length, by rw [← hlen, Nat.mul_comm]⟩

/-- `encodeLang` distributes over intersections (`⊓`). -/
theorem encodeLang_inter {α : Type*} (E : AlphabetEncoding α) (A B : Language α) :
    encodeLang E (A ⊓ B) = encodeLang E A ⊓ encodeLang E B := by
  ext x
  simp only [Language.mem_inf, mem_encodeLang_iff]
  constructor
  · rintro ⟨w, ⟨hA, hB⟩, rfl⟩; exact ⟨⟨w, hA, rfl⟩, ⟨w, hB, rfl⟩⟩
  · rintro ⟨⟨w₁, hA, h1⟩, ⟨w₂, hB, h2⟩⟩
    have hw : w₁ = w₂ := encodeWord_injective E (h1.trans h2.symm)
    exact ⟨w₁, ⟨hA, hw ▸ hB⟩, h1⟩

/-- `encodeLang` distributes over unions (`⊔`). -/
theorem encodeLang_union {α : Type*} (E : AlphabetEncoding α) (A B : Language α) :
    encodeLang E (A ⊔ B) = encodeLang E A ⊔ encodeLang E B := by
  ext x
  change (∃ w, (w ∈ A ∨ w ∈ B) ∧ encodeWord E w = x) ↔
    (∃ w ∈ A, encodeWord E w = x) ∨ (∃ w ∈ B, encodeWord E w = x)
  constructor
  · rintro ⟨w, hA | hB, rfl⟩
    · exact Or.inl ⟨w, hA, rfl⟩
    · exact Or.inr ⟨w, hB, rfl⟩
  · rintro (⟨w, hA, rfl⟩ | ⟨w, hB, rfl⟩)
    · exact ⟨w, Or.inl hA, rfl⟩
    · exact ⟨w, Or.inr hB, rfl⟩

/-- `encodeLang` of complement equals valid encodings intersected with complement of
`encodeLang`. -/
theorem encodeLang_compl {α : Type*} (E : AlphabetEncoding α) (A : Language α) :
    encodeLang E Aᶜ = encodeLang E (⊤ : Language α) ⊓ (encodeLang E A)ᶜ := by
  ext x
  simp only [Language.mem_inf, mem_encodeLang_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨w, trivial, rfl⟩, ?_⟩
    rintro ⟨u, hu, heq⟩
    exact hw ((encodeWord_injective E heq) ▸ hu)
  · rintro ⟨⟨w, _, rfl⟩, hnot⟩
    exact ⟨w, fun hw => hnot ⟨w, hw, rfl⟩, rfl⟩

/-- Constant-depth reduction closure under intersection (`⊓`). -/
theorem CDReduces.inter {α β : Type*} {E₁ : AlphabetEncoding α} {E₂ : AlphabetEncoding β}
    {A₁ A₂ : Language α} {B : Language β}
    (h₁ : CDReduces E₁ E₂ A₁ B) (h₂ : CDReduces E₁ E₂ A₂ B) :
    CDReduces E₁ E₂ (A₁ ⊓ A₂) B := by
  rw [cdReduces_iff] at h₁ h₂ ⊢
  rw [encodeLang_inter]
  exact h₁.inf h₂

/-- Constant-depth reduction closure under union (`⊔`). -/
theorem CDReduces.union {α β : Type*} {E₁ : AlphabetEncoding α} {E₂ : AlphabetEncoding β}
    {A₁ A₂ : Language α} {B : Language β}
    (h₁ : CDReduces E₁ E₂ A₁ B) (h₂ : CDReduces E₁ E₂ A₂ B) :
    CDReduces E₁ E₂ (A₁ ⊔ A₂) B := by
  rw [cdReduces_iff] at h₁ h₂ ⊢
  rw [encodeLang_union]
  exact h₁.sup h₂

/-- Constant-depth reduction closure under complement. -/
theorem CDReduces.compl {α β : Type*} {E₁ : AlphabetEncoding α} {E₂ : AlphabetEncoding β}
    {A : Language α} {B : Language β} (h : CDReduces E₁ E₂ A B) :
    CDReduces E₁ E₂ Aᶜ B := by
  rw [cdReduces_iff] at h ⊢
  rw [encodeLang_compl]
  exact (CDReducesBool.of_AC0 (validEncodingLang_mem_AC0 E₁)).inf h.compl

/-- Constant-depth reduction of `⊤` to any oracle language. -/
theorem CDReduces.univ {α β : Type*} (E₁ : AlphabetEncoding α) (E₂ : AlphabetEncoding β)
    (B : Language β) : CDReduces E₁ E₂ (⊤ : Language α) B :=
  CDReducesBool.of_AC0 (validEncodingLang_mem_AC0 E₁)

/-- Constant-depth reduction closure under finite intersections over a `Finset`. -/
theorem CDReduces.biInter_finset {ι α β : Type*} {E₁ : AlphabetEncoding α}
    {E₂ : AlphabetEncoding β} (s : Finset ι) (A : ι → Language α) (B : Language β)
    (h : ∀ i ∈ s, CDReduces E₁ E₂ (A i) B) :
    CDReduces E₁ E₂ ({ w | ∀ i ∈ s, w ∈ A i } : Language α) B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : ({ w | ∀ i ∈ (∅ : Finset ι), w ∈ A i } : Language α) = ⊤ := by ext w; simp
    rw [heq]; exact CDReduces.univ E₁ E₂ B
  | @insert a s ha ih =>
    have heq : ({ w | ∀ i ∈ insert a s, w ∈ A i } : Language α) =
        A a ⊓ ({ w | ∀ i ∈ s, w ∈ A i } : Language α) := by
      ext w
      change (∀ i ∈ insert a s, w ∈ A i) ↔ w ∈ A a ∧ ∀ i ∈ s, w ∈ A i
      simp
    rw [heq]
    exact (h a (Finset.mem_insert_self a s)).inter
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Constant-depth reduction closure under finite unions over a `Finset`. -/
theorem CDReduces.biUnion_finset {ι α β : Type*} {E₁ : AlphabetEncoding α}
    {E₂ : AlphabetEncoding β} (s : Finset ι) (A : ι → Language α) (B : Language β)
    (h : ∀ i ∈ s, CDReduces E₁ E₂ (A i) B) :
    CDReduces E₁ E₂ ({ w | ∃ i ∈ s, w ∈ A i } : Language α) B := by
  have hcompl := CDReduces.biInter_finset s (fun i => (A i)ᶜ) B fun i hi => (h i hi).compl
  have heq : ({ w | ∃ i ∈ s, w ∈ A i } : Language α) =
      ({ w | ∀ i ∈ s, w ∈ (A i)ᶜ } : Language α)ᶜ := by
    ext w
    change (∃ i ∈ s, w ∈ A i) ↔ ¬ ∀ i ∈ s, w ∉ A i
    push Not; rfl
  rw [heq]
  exact hcompl.compl

/-- Helper circuit computing the `idx`-th output bit of `p ++ u ++ m ++ v ++ s` when the separator
`none` sits at position `pos : Fin r` in an encoded word of length `r`. -/
private noncomputable def markedWrapOutBit {α : Type*}
    (Eopt : AlphabetEncoding (Option α)) (Eα : AlphabetEncoding α)
    (p m s : List α) {n r : ℕ} (hmul : r * Eopt.width = n) (hr1 : 1 ≤ r) (pos : Fin r)
    (idx : Fin ((p.length + m.length + s.length + (r - 1)) * Eα.width)) :
    Circuit Unbounded.signature n 1 := by
  classical
  let outLen : ℕ := p.length + m.length + s.length + (r - 1)
  let q : Fin outLen := ⟨idx.val / Eα.width,
    Nat.div_lt_of_lt_mul (Nat.mul_comm outLen Eα.width ▸ idx.isLt)⟩
  let b : Fin Eα.width := ⟨idx.val % Eα.width, Nat.mod_lt idx.val Eα.pos⟩
  exact
    if h1 : q.val < p.length then
      Unbounded.constCircuit (Signature.Hom.id _) (Eα.encode p[q.val] b)
    else if h2 : q.val < p.length + pos.val then
      let src : Fin r := ⟨q.val - p.length, by omega⟩
      let fn : BitString Eopt.width → Bool := fun v =>
        if h : ∃ a : α, Eopt.encode (some a) = v then Eα.encode (Classical.choose h) b else false
      (unboundedDNF fn (fun t => ⟨src.val * Eopt.width + t.val, by
        have : src.val * Eopt.width + t.val < r * Eopt.width := by
          calc src.val * Eopt.width + t.val < src.val * Eopt.width + Eopt.width :=
                Nat.add_lt_add_left t.isLt _
            _ = (src.val + 1) * Eopt.width := by ring
            _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ src.isLt
        omega⟩)).toCircuit
    else if h3 : q.val < p.length + pos.val + m.length then
      Unbounded.constCircuit (Signature.Hom.id _) (Eα.encode m[q.val - (p.length + pos.val)] b)
    else if h4 : q.val < p.length + (r - 1) + m.length then
      let src : Fin r := ⟨pos.val + 1 + (q.val - (p.length + pos.val + m.length)), by omega⟩
      let fn : BitString Eopt.width → Bool := fun v =>
        if h : ∃ a : α, Eopt.encode (some a) = v then Eα.encode (Classical.choose h) b else false
      (unboundedDNF fn (fun t => ⟨src.val * Eopt.width + t.val, by
        have : src.val * Eopt.width + t.val < r * Eopt.width := by
          calc src.val * Eopt.width + t.val < src.val * Eopt.width + Eopt.width :=
                Nat.add_lt_add_left t.isLt _
            _ = (src.val + 1) * Eopt.width := by ring
            _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ src.isLt
        omega⟩)).toCircuit
    else
      Unbounded.constCircuit (Signature.Hom.id _)
        (Eα.encode (s[q.val - (p.length + (r - 1) + m.length)]'(by omega)) b)

private theorem markedWrapOutBit_depth_le {α : Type*}
    (Eopt : AlphabetEncoding (Option α)) (Eα : AlphabetEncoding α)
    (p m s : List α) {n r : ℕ} (hmul : r * Eopt.width = n) (hr1 : 1 ≤ r) (pos : Fin r)
    (idx : Fin ((p.length + m.length + s.length + (r - 1)) * Eα.width)) :
    (markedWrapOutBit Eopt Eα p m s hmul hr1 pos idx).depth ≤ 3 := by
  unfold markedWrapOutBit; dsimp only; split_ifs
  · exact (Unbounded.depth_constCircuit_le _).trans (by decide)
  · exact (Formula.depth_toCircuit_le _).trans (depth_unboundedDNF_le _ _)
  · exact (Unbounded.depth_constCircuit_le _).trans (by decide)
  · exact (Formula.depth_toCircuit_le _).trans (depth_unboundedDNF_le _ _)
  · exact (Unbounded.depth_constCircuit_le _).trans (by decide)

private theorem markedWrapOutBit_size_le {α : Type*}
    (Eopt : AlphabetEncoding (Option α)) (Eα : AlphabetEncoding α)
    (p m s : List α) {n r : ℕ} (hmul : r * Eopt.width = n) (hr1 : 1 ≤ r) (pos : Fin r)
    (idx : Fin ((p.length + m.length + s.length + (r - 1)) * Eα.width)) :
    (markedWrapOutBit Eopt Eα p m s hmul hr1 pos idx).size ≤
      2 ^ Eopt.width * (Eopt.width + 1) + 1 := by
  unfold markedWrapOutBit; dsimp only; split_ifs
  · rw [Unbounded.size_constCircuit]; exact Nat.le_add_left 1 _
  · rw [Formula.size_toCircuit]; exact size_unboundedDNF_le _ _
  · rw [Unbounded.size_constCircuit]; exact Nat.le_add_left 1 _
  · rw [Formula.size_toCircuit]; exact size_unboundedDNF_le _ _
  · rw [Unbounded.size_constCircuit]; exact Nat.le_add_left 1 _

private theorem markedWrapOutBit_eval {α : Type*}
    (Eopt : AlphabetEncoding (Option α)) (Eα : AlphabetEncoding α)
    (p m s : List α) {n r : ℕ} (hmul : r * Eopt.width = n) (hr1 : 1 ≤ r) (pos : Fin r)
    (x : BitString n) (w : Fin r → Option α)
    (hblock : ∀ (j : Fin r) (t : Fin Eopt.width) (hlt : j.val * Eopt.width + t.val < n),
      x ⟨j.val * Eopt.width + t.val, hlt⟩ = Eopt.encode (w j) t)
    (u v : List α) (hu_len : u.length = pos.val) (hv_len : v.length = r - 1 - pos.val)
    (hu_at : ∀ (j : Fin r) (h1 : j.val < u.length), w j = some (u[j.val]'h1))
    (hv_at : ∀ (j : Fin r) (h3 : u.length < j.val),
      w j = some (v[j.val - (u.length + 1)]'(by have := j.isLt; omega))) :
    List.ofFn (fun idx : Fin ((p.length + m.length + s.length + (r - 1)) * Eα.width) =>
      (markedWrapOutBit Eopt Eα p m s hmul hr1 pos idx).eval Unbounded.interpretation x 0) =
      encodeWord Eα (p ++ u ++ m ++ v ++ s) := by
  classical
  let outLen : ℕ := p.length + m.length + s.length + (r - 1)
  have hword_len : (p ++ u ++ m ++ v ++ s).length = outLen := by
    simp [outLen, hu_len, hv_len]; omega
  refine List.ext_getElem (by rw [List.length_ofFn, encodeWord_length, hword_len])
    fun t ht₁ ht₂ => ?_
  simp only [List.length_ofFn] at ht₁
  let q : Fin outLen := ⟨t / Eα.width,
    Nat.div_lt_of_lt_mul (Nat.mul_comm outLen Eα.width ▸ ht₁)⟩
  let b : Fin Eα.width := ⟨t % Eα.width, Nat.mod_lt t Eα.pos⟩
  have ht_eq : q.val * Eα.width + b.val = t := by
    simpa [q, b, Nat.mul_comm] using Nat.div_add_mod t Eα.width
  rw [List.getElem_ofFn]
  have hget := encodeWord_ofFn_getElem Eα
    (fun j : Fin outLen => (p ++ u ++ m ++ v ++ s)[j.val]'(by omega)) q b
    (by rw [encodeWord_length, List.length_ofFn, ht_eq]; exact ht₁)
  have hlist_eq : List.ofFn (fun j : Fin outLen => (p ++ u ++ m ++ v ++ s)[j.val]'(by omega)) =
      p ++ u ++ m ++ v ++ s :=
    List.ext_getElem (by rw [List.length_ofFn, hword_len]) fun k _ _ => by simp
  have hrhs : (encodeWord Eα (p ++ u ++ m ++ v ++ s))[t]'ht₂ =
      Eα.encode ((p ++ u ++ m ++ v ++ s)[q.val]'(by omega)) b := by
    have hget' : (encodeWord Eα (List.ofFn fun j : Fin outLen =>
        (p ++ u ++ m ++ v ++ s)[j.val]'(by omega)))[t]'(by rw [hlist_eq]; exact ht₂) =
        Eα.encode ((p ++ u ++ m ++ v ++ s)[q.val]'(by omega)) b := by
      simpa only [ht_eq] using hget
    convert hget' using 1
    simp only [hlist_eq]
  rw [hrhs]
  unfold markedWrapOutBit; dsimp only
  have hqv : t / Eα.width = q.val := rfl
  have hbv : (⟨t % Eα.width, Nat.mod_lt t Eα.pos⟩ : Fin Eα.width) = b := rfl
  simp only [hqv, hbv]
  split_ifs with h1 h2 h3 h4
  · rw [Unbounded.eval_constCircuit]; congr 1
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
  · rw [Formula.eval_toCircuit, eval_unboundedDNF]
    have hbl : ∀ (hsrc : ∀ t' : Fin Eopt.width, (q.val - p.length) * Eopt.width + t'.val < n),
        (fun t' : Fin Eopt.width => x ⟨(q.val - p.length) * Eopt.width + t'.val, hsrc t'⟩) =
        Eopt.encode (some (u[q.val - p.length]'(by omega))) := fun hsrc => by
      funext t'; rw [hblock ⟨q.val - p.length, by omega⟩ t', hu_at ⟨q.val - p.length, by omega⟩
        (by dsimp only; omega)]
    have hsrc : ∀ t' : Fin Eopt.width, (q.val - p.length) * Eopt.width + t'.val < n := fun t' => by
      have : (q.val - p.length) * Eopt.width + t'.val < r * Eopt.width := by
        calc (q.val - p.length) * Eopt.width + t'.val
            < (q.val - p.length) * Eopt.width + Eopt.width := Nat.add_lt_add_left t'.isLt _
          _ = (q.val - p.length + 1) * Eopt.width := by ring
          _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ (by omega)
      omega
    have hex : ∃ a : α, Eopt.encode (some a) =
        (fun t' : Fin Eopt.width => x ⟨(q.val - p.length) * Eopt.width + t'.val, hsrc t'⟩) :=
      ⟨u[q.val - p.length]'(by omega), (hbl hsrc).symm⟩
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = u[q.val - p.length]'(by omega) :=
      Option.some.inj (Eopt.injective ((Classical.choose_spec hex).trans (hbl hsrc)))
    rw [hch]; congr 1
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega)]
  · rw [Unbounded.eval_constCircuit]; congr 1
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, hu_len]
  · rw [Formula.eval_toCircuit, eval_unboundedDNF]
    have hbl : ∀ (hsrc : ∀ t' : Fin Eopt.width,
        (pos.val + 1 + (q.val - (p.length + pos.val + m.length))) * Eopt.width + t'.val < n),
        (fun t' : Fin Eopt.width =>
          x ⟨(pos.val + 1 + (q.val - (p.length + pos.val + m.length))) * Eopt.width + t'.val,
            hsrc t'⟩) =
        Eopt.encode (some (v[q.val - (p.length + pos.val + m.length)]'(by omega))) := fun hsrc => by
      funext t'
      rw [hblock ⟨pos.val + 1 + (q.val - (p.length + pos.val + m.length)), by omega⟩ t',
        hv_at ⟨pos.val + 1 + (q.val - (p.length + pos.val + m.length)), by omega⟩
          (by dsimp only; omega)]
      congr 3; dsimp only; omega
    have hsrc : ∀ t' : Fin Eopt.width,
        (pos.val + 1 + (q.val - (p.length + pos.val + m.length))) * Eopt.width + t'.val < n :=
      fun t' => by
        have : (pos.val + 1 + (q.val - (p.length + pos.val + m.length))) * Eopt.width + t'.val <
            r * Eopt.width := by
          calc (pos.val + 1 + (q.val - (p.length + pos.val + m.length))) * Eopt.width + t'.val
              < (pos.val + 1 + (q.val - (p.length + pos.val + m.length))) * Eopt.width +
                  Eopt.width := Nat.add_lt_add_left t'.isLt _
            _ = (pos.val + 1 + (q.val - (p.length + pos.val + m.length)) + 1) * Eopt.width := by
                  ring
            _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ (by omega)
        omega
    have hex : ∃ a : α, Eopt.encode (some a) =
        (fun t' : Fin Eopt.width =>
          x ⟨(pos.val + 1 + (q.val - (p.length + pos.val + m.length))) * Eopt.width + t'.val,
            hsrc t'⟩) :=
      ⟨v[q.val - (p.length + pos.val + m.length)]'(by omega), (hbl hsrc).symm⟩
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex =
        v[q.val - (p.length + pos.val + m.length)]'(by omega) :=
      Option.some.inj (Eopt.injective ((Classical.choose_spec hex).trans (hbl hsrc)))
    rw [hch]; congr 1
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, hu_len]
  · rw [Unbounded.eval_constCircuit]; congr 1
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, hu_len, hv_len]
    congr 1; omega

/-- Constant-depth reduction for fixed-context wrapping around a marked split $u \# v$:
$\{u \# v \mid p u m v s \in L\} \le_{\mathrm{cd}} L$. -/
theorem CDReduces.of_markedContextWrap {α : Type*}
    (Eopt : AlphabetEncoding (Option α)) (Eα : AlphabetEncoding α)
    (L : Language α) (p m s : List α) :
    CDReduces Eopt Eα
      ({ w | ∃ u v : List α,
          w = u.map some ++ [none] ++ v.map some ∧ p ++ u ++ m ++ v ++ s ∈ L } :
        Language (Option α)) L := by
  classical
  let Kopt := 2 ^ Eopt.width * (Eopt.width + 1) + 1
  let Cpad := p.length + m.length + s.length
  refine ⟨7, fun n => n * Kopt + (n + 1) * (n * Kopt + (n + Cpad) * Eα.width * Kopt + 6) + 4,
    fun n => (n + Cpad) * Eα.width, by fun_prop, by fun_prop, fun n => ?_⟩
  by_cases hdiv : Eopt.width ∣ n ∧ 1 ≤ n / Eopt.width
  · obtain ⟨⟨r, hr⟩, hrpos⟩ := hdiv
    have hr_eq : n / Eopt.width = r := by rw [hr, Nat.mul_div_cancel_left r Eopt.pos]
    have hr1 : 1 ≤ r := hr_eq ▸ hrpos
    have hmul : r * Eopt.width = n := by rw [hr, Nat.mul_comm]
    have hr_le : r ≤ n := by have := Eopt.pos; rw [hr]; exact Nat.le_mul_of_pos_left r this
    let validC : Circuit unboundedOracleSignature n 1 :=
      ((validEncodingCircuit Eopt r).comp
        (Circuit.wiring Unbounded.signature (fun t => Fin.cast hmul t))).mapOp toUnboundedOracle
    let outLen : ℕ := Cpad + (r - 1)
    let posBranch : Fin r → Circuit unboundedOracleSignature n 1 := fun pos =>
      let letterCheck : Fin r → Formula Unbounded.signature n := fun j =>
        let fn : BitString Eopt.width → Bool :=
          if j = pos then fun v => decide (Eopt.encode none = v)
          else fun v => decide (∃ a : α, Eopt.encode (some a) = v)
        unboundedDNF fn (fun t => ⟨j.val * Eopt.width + t.val, by
          have : j.val * Eopt.width + t.val < r * Eopt.width := by
            calc j.val * Eopt.width + t.val < j.val * Eopt.width + Eopt.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (j.val + 1) * Eopt.width := by ring
              _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ j.isLt
          omega⟩)
      let posC : Circuit unboundedOracleSignature n 1 :=
        (Formula.gate (σ := Unbounded.signature) (.and r) letterCheck).toCircuit.mapOp
          toUnboundedOracle
      let qC : Circuit unboundedOracleSignature n 1 :=
        (Circuit.oneGate (σ := unboundedOracleSignature) (.query (outLen * Eα.width)) id).comp
          ((Circuit.pi (markedWrapOutBit Eopt Eα p m s hmul hr1 pos)).mapOp toUnboundedOracle)
      Unbounded.binCircuit toUnboundedOracle (.and 2) rfl posC qC
    let orC : Circuit unboundedOracleSignature n 1 :=
      ((Circuit.oneGate (σ := Unbounded.signature) (.or r) id).mapOp toUnboundedOracle).comp
        (Circuit.pi posBranch)
    let fullC : Circuit unboundedOracleSignature n 1 :=
      Unbounded.binCircuit toUnboundedOracle (.and 2) rfl validC orC
    refine ⟨fullC, fun x => ?_, ?_, ?_, ?_, ?_⟩
    · funext o; rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff]
      simp only [fullC, Unbounded.eval_binCircuit_and, Bool.and_eq_true, Language.slice_eq_true_iff]
      have hvalid : validC.eval (unboundedOracleInterp (encodeLang Eα L)) x 0 = true ↔
          ∃ w : Fin r → Option α, List.ofFn x = encodeWord Eopt (List.ofFn w) := by
        simp only [validC, Circuit.eval_mapOp (I := Unbounded.interpretation), Circuit.eval_comp,
          eval_validEncodingCircuit]
        constructor <;> rintro ⟨w, hw⟩ <;>
          refine ⟨w, List.ext_getElem (by simp [hmul]) fun t ht₁ ht₂ => ?_⟩
        · have h1 := congrArg (fun l : List Bool => l[t]?) hw
          simp only [List.length_ofFn] at ht₁
          rw [List.getElem?_eq_getElem (by simp [hmul, ht₁]),
            List.getElem?_eq_getElem ht₂] at h1
          simpa using (Option.some.inj h1)
        · have h1 := congrArg (fun l : List Bool => l[t]?) hw
          simp only [List.length_ofFn] at ht₁
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem ht₂] at h1
          simpa using (Option.some.inj h1)
      have hblock : ∀ (w : Fin r → Option α), List.ofFn x = encodeWord Eopt (List.ofFn w) →
          ∀ (j : Fin r) (t : Fin Eopt.width) (hlt : j.val * Eopt.width + t.val < n),
            x ⟨j.val * Eopt.width + t.val, hlt⟩ = Eopt.encode (w j) t := by
        intro w hw j t hlt
        have h1 := congrArg (fun l : List Bool => l[j.val * Eopt.width + t.val]?) hw
        rw [List.getElem?_eq_getElem (by simp [hlt]),
          List.getElem?_eq_getElem (by simp [hmul, hlt]),
          List.getElem_ofFn, encodeWord_ofFn_getElem Eopt w j t (by simp [hmul, hlt])] at h1
        exact Option.some.inj h1
      have hor : ∀ (w : Fin r → Option α), List.ofFn x = encodeWord Eopt (List.ofFn w) →
          (orC.eval (unboundedOracleInterp (encodeLang Eα L)) x 0 = true ↔
            ∃ u v : List α,
              List.ofFn w = u.map some ++ [none] ++ v.map some ∧
              p ++ u ++ m ++ v ++ s ∈ L) := by
        intro w hw
        simp only [orC, Circuit.eval_comp, Circuit.eval_mapOp (I := Unbounded.interpretation),
          Circuit.eval_oneGate, Unbounded.interpretation_or, decide_eq_true_iff, Circuit.eval_pi,
          id_eq]
        constructor
        · rintro ⟨pos, hpos⟩
          simp only [posBranch, Unbounded.eval_binCircuit_and, Bool.and_eq_true,
            Circuit.eval_mapOp (I := Unbounded.interpretation), Formula.eval_toCircuit,
            Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff,
            eval_unboundedDNF, Circuit.eval_comp, Circuit.eval_oneGate,
            unboundedOracleInterp_query, Circuit.eval_pi, id_eq, Language.slice_eq_true_iff] at hpos
          obtain ⟨hchk, hq⟩ := hpos
          have hw_pos : w pos = none := by
            have h0 := hchk pos
            simp only [↓reduceIte, decide_eq_true_eq] at h0
            exact Eopt.injective ((funext fun t => (hblock w hw pos t _).symm).trans h0.symm)
          have hw_ne : ∀ j : Fin r, j ≠ pos → ∃ a : α, w j = some a := by
            intro j hj
            have h0 := hchk j
            simp only [hj, ↓reduceIte, decide_eq_true_eq] at h0
            obtain ⟨a, ha⟩ := h0
            exact ⟨a, Eopt.injective ((funext fun t => (hblock w hw j t _).symm).trans ha.symm)⟩
          let uf : Fin pos.val → α := fun i =>
            Classical.choose (hw_ne ⟨i.val, by omega⟩ (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega))
          let vf : Fin (r - 1 - pos.val) → α := fun i =>
            Classical.choose (hw_ne ⟨pos.val + 1 + i.val, by omega⟩ (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega))
          have huf : ∀ i : Fin pos.val, w ⟨i.val, by omega⟩ = some (uf i) := fun i =>
            Classical.choose_spec (hw_ne ⟨i.val, by omega⟩ (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega))
          have hvf : ∀ i : Fin (r - 1 - pos.val),
              w ⟨pos.val + 1 + i.val, by omega⟩ = some (vf i) := fun i =>
            Classical.choose_spec (hw_ne ⟨pos.val + 1 + i.val, by omega⟩ (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega))
          have hw_eq : List.ofFn w =
              (List.ofFn uf).map some ++ [none] ++ (List.ofFn vf).map some := by
            refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
            rw [List.getElem_ofFn]
            by_cases hlt : t < pos.val
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_ofFn]
              exact huf ⟨t, hlt⟩
            · by_cases heq : t = pos.val
              · rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_ofFn, heq, Nat.sub_self,
                  List.getElem_singleton]
                exact hw_pos
              · rw [List.getElem_append_right (by simp; omega), List.getElem_map,
                  List.getElem_ofFn]
                have := hvf ⟨t - (pos.val + 1), by simp at ht₁; omega⟩
                simpa [show pos.val + 1 + (t - (pos.val + 1)) = t by omega] using this
          refine ⟨List.ofFn uf, List.ofFn vf, hw_eq, ?_⟩
          have hbits := markedWrapOutBit_eval Eopt Eα p m s hmul hr1 pos x w (hblock w hw)
            (List.ofFn uf) (List.ofFn vf) (by simp) (by simp)
            (fun j h1 => by
              simp only [List.length_ofFn] at h1
              rw [List.getElem_ofFn]; exact huf ⟨j.val, h1⟩)
            (fun j h3 => by
              simp only [List.length_ofFn] at h3
              rw [List.getElem_ofFn]
              simpa [show pos.val + 1 + (j.val - (pos.val + 1)) = j.val by omega] using
                hvf ⟨j.val - (pos.val + 1), by omega⟩)
          rwa [hbits, encodeWord_mem_encodeLang] at hq
        · rintro ⟨u, v, huv, hLmem⟩
          have hlen_uv : u.length + 1 + v.length = r := by
            have := congrArg List.length huv; simp at this; omega
          let pos : Fin r := ⟨u.length, by omega⟩
          refine ⟨pos, ?_⟩
          simp only [posBranch, Unbounded.eval_binCircuit_and, Bool.and_eq_true,
            Circuit.eval_mapOp (I := Unbounded.interpretation), Formula.eval_toCircuit,
            Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff,
            eval_unboundedDNF, Circuit.eval_comp, Circuit.eval_oneGate,
            unboundedOracleInterp_query, Circuit.eval_pi, id_eq, Language.slice_eq_true_iff]
          have hw_at : ∀ j : Fin r,
              ((h1 : j.val < u.length) → w j = some (u[j.val]'h1)) ∧
              (j.val = u.length → w j = none) ∧
              ((h3 : u.length < j.val) →
                w j = some (v[j.val - (u.length + 1)]'(by have := j.isLt; omega))) := by
            intro j
            have hget := congrArg (fun l : List (Option α) => l[j.val]?) huv
            rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn] at hget
            refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
            · rw [List.getElem?_eq_getElem (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp [h1]), List.getElem_map] at hget
              exact Option.some.inj hget
            · rw [List.getElem?_eq_getElem (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)] at hget
              have hsub : j.val - u.length = 0 := by omega
              simp only [List.length_map, hsub, List.getElem_singleton] at hget
              exact Option.some.inj hget
            · rw [List.getElem?_eq_getElem (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_map] at hget
              simpa using Option.some.inj hget
          refine ⟨fun j => ?_, ?_⟩
          · split_ifs with hj
            · rw [decide_eq_true_eq]
              funext t; rw [hblock w hw j t _, (hw_at j).2.1 (by rw [hj])]
            · rw [decide_eq_true_eq]
              have hne : j.val ≠ u.length := fun h => hj (Fin.ext h)
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · refine ⟨u[j.val]'(by omega), funext fun t => ?_⟩
                rw [hblock w hw j t _, (hw_at j).1 hlt]
              · refine ⟨v[j.val - (u.length + 1)]'(by omega), funext fun t => ?_⟩
                rw [hblock w hw j t _, (hw_at j).2.2 hgt]
          · have hbits := markedWrapOutBit_eval Eopt Eα p m s hmul hr1 pos x w (hblock w hw)
              u v rfl (by dsimp only [pos]; omega) (fun j h1 => (hw_at j).1 h1)
              (fun j h3 => (hw_at j).2.2 h3)
            rw [hbits, encodeWord_mem_encodeLang]; exact hLmem
      constructor
      · rintro ⟨hv, ho⟩
        obtain ⟨w, hw⟩ := hvalid.mp hv
        exact ⟨List.ofFn w, (hor w hw).mp ho, hw.symm⟩
      · rintro ⟨u, hu, huenc⟩
        have hulen : u.length = r := by
          have := congrArg List.length huenc
          simp only [encodeWord_length, List.length_ofFn, ← hmul] at this
          exact Nat.eq_of_mul_eq_mul_right Eopt.pos this
        let w : Fin r → Option α := fun i => u[i.val]'(by omega)
        have huw : List.ofFn w = u := List.ext_getElem (by simp [hulen]) fun t _ _ => by simp [w]
        have hw : List.ofFn x = encodeWord Eopt (List.ofFn w) := by rw [huw, huenc]
        exact ⟨hvalid.mpr ⟨w, hw⟩, (hor w hw).mpr (huw.symm ▸ hu)⟩
    · refine (Unbounded.depth_binCircuit_le _ rfl validC orC).trans ?_
      have hv : validC.depth ≤ 4 := by
        simp only [validC, Circuit.depth_mapOp]
        exact (Circuit.depth_comp_le _ _).trans
          (by rw [Circuit.depth_wiring]; exact depth_validEncodingCircuit_le Eopt r)
      have ho : orC.depth ≤ 6 := by
        refine (Circuit.depth_comp_le _ _).trans ?_
        rw [Circuit.depth_mapOp, Circuit.depth_oneGate]
        have hpi : (Circuit.pi posBranch).depth ≤ 5 := Circuit.depth_pi_le posBranch fun pos => by
          dsimp only [posBranch]
          refine (Unbounded.depth_binCircuit_le _ rfl _ _).trans ?_
          refine Nat.add_le_add_right (max_le ?_ ?_) 1
          · rw [Circuit.depth_mapOp]
            refine (Formula.depth_toCircuit_le _).trans ?_
            rw [Formula.depth]
            exact Nat.add_le_add_right (Finset.sup_le fun j _ => depth_unboundedDNF_le _ _) 1
          · refine (Circuit.depth_comp_le _ _).trans ?_
            rw [Circuit.depth_oneGate, Circuit.depth_mapOp]
            exact Nat.add_le_add_left
              (Circuit.depth_pi_le _ (D := 3)
                (markedWrapOutBit_depth_le Eopt Eα p m s hmul hr1 pos)) 1
        omega
      omega
    · rw [Unbounded.size_binCircuit]
      have hv : validC.size ≤ r * Kopt + 1 := by
        simp only [validC, Circuit.size_mapOp, Circuit.size_comp, Circuit.size_wiring, zero_add]
        exact size_validEncodingCircuit_le Eopt r
      have hbr : ∀ pos : Fin r, (posBranch pos).size ≤
          n * Kopt + (n + Cpad) * Eα.width * Kopt + 6 := fun pos => by
        dsimp only [posBranch]
        rw [Unbounded.size_binCircuit, Circuit.size_mapOp, Formula.size_toCircuit, Formula.size,
          Circuit.size_comp, Circuit.size_oneGate, Circuit.size_mapOp, Circuit.size_pi]
        refine Nat.le_trans
          (Nat.add_le_add_right
            (Nat.add_le_add
              (Nat.add_le_add_right (?_ : _ ≤ r * Kopt) 1)
              (Nat.add_le_add_right (?_ : _ ≤ outLen * Eα.width * Kopt) 1)) 1) ?_
        · exact (Finset.sum_le_sum fun j _ => size_unboundedDNF_le _ _).trans (by simp [Kopt])
        · exact (Finset.sum_le_sum fun idx _ =>
            markedWrapOutBit_size_le Eopt Eα p m s hmul hr1 pos idx).trans
              (by simp [Kopt, outLen, Cpad])
        · have h1 : r * Kopt ≤ n * Kopt := Nat.mul_le_mul_right Kopt hr_le
          have h2 : outLen * Eα.width * Kopt ≤ (n + Cpad) * Eα.width * Kopt :=
            Nat.mul_le_mul_right Kopt (Nat.mul_le_mul_right Eα.width (by simp [outLen]; omega))
          omega
      have ho : orC.size ≤ (n + 1) * (n * Kopt + (n + Cpad) * Eα.width * Kopt + 6) + 1 := by
        simp only [orC, Circuit.size_comp, Circuit.size_mapOp, Circuit.size_oneGate,
          Circuit.size_pi]
        have hsum : (∑ pos : Fin r, (posBranch pos).size) ≤
            (n + 1) * (n * Kopt + (n + Cpad) * Eα.width * Kopt + 6) := by
          have hs : (∑ pos : Fin r, (posBranch pos).size) ≤
              r * (n * Kopt + (n + Cpad) * Eα.width * Kopt + 6) :=
            (Finset.sum_le_sum fun pos _ => hbr pos).trans (by simp)
          exact hs.trans (Nat.mul_le_mul_right _ (by omega))
        exact Nat.add_le_add_right hsum 1
      have h1 : r * Kopt ≤ n * Kopt := Nat.mul_le_mul_right Kopt hr_le
      dsimp only; omega
    · refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) ?_)
      refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_pi fun pos => ?_)
      refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) ?_)
      exact oracleArityAtMost_comp
        (oracleArityAtMost_oneGate_query _ _
          (Nat.mul_le_mul_right Eα.width (by simp [outLen]; omega)))
        (oracleArityAtMost_mapOp _ _)
    · refine noOracleToOraclePath_binCircuit (.and 2) rfl (noOracleToOraclePath_mapOp _) ?_
      refine noOracleToOraclePath_comp_right (oracleFree_mapOp _)
        (noOracleToOraclePath_pi fun pos => ?_)
      refine noOracleToOraclePath_binCircuit (.and 2) rfl (noOracleToOraclePath_mapOp _) ?_
      exact noOracleToOraclePath_comp_left (noOracleToOraclePath_oneGate_query _ _)
        (oracleFree_mapOp _)
  · refine ⟨Unbounded.constCircuit toUnboundedOracle false, fun x => ?_,
      (Unbounded.depth_constCircuit_le false).trans (by decide),
      by rw [Unbounded.size_constCircuit]; dsimp only; omega, oracleArityAtMost_mapOp _ _,
      noOracleToOraclePath_mapOp _⟩
    funext o; rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_constCircuit]
    symm; rw [Bool.eq_false_iff]; intro hmem
    rw [Language.slice_eq_true_iff] at hmem
    obtain ⟨w, ⟨u, v, rfl, _⟩, hwenc⟩ := hmem
    have hlen : (u.length + 1 + v.length) * Eopt.width = n := by
      have := congrArg List.length hwenc; simp [encodeWord_length] at this; linarith
    have hdvd : Eopt.width ∣ n := ⟨u.length + 1 + v.length, by rw [← hlen, Nat.mul_comm]⟩
    have hdiv_eq : n / Eopt.width = u.length + 1 + v.length := by
      rw [← hlen, Nat.mul_div_cancel _ Eopt.pos]
    exact hdiv ⟨hdvd, by omega⟩

/-! ### Proposition `prop not wls`: non-weakly-length-synchronous VPLs are $\mathsf{TC}^0$-hard -/

/-- Helper: context product along a Boolean list of idempotent contexts `(c₁, c₂)` of equal
right parts. -/
private theorem list_prod_contexts_same_right {α : Type*} {V : VPAlphabet α}
    (c₁ c₂ : Context V) (hright : c₁.right = c₂.right) (l : List Bool) :
    let C := (l.map fun b => if b then c₁ ^ c₂.left.length else c₂ ^ c₁.left.length).prod
    C.left = l.flatMap (fun b =>
      if b then listPow c₁.left c₂.left.length else listPow c₂.left c₁.left.length) ∧
    C.right =
      listPow c₁.right (l.count true * c₂.left.length + l.count false * c₁.left.length) := by
  induction l with
  | nil => simp [listPow_zero]
  | cons b l ih =>
    obtain ⟨ihl, ihr⟩ := ih
    simp only [List.map_cons, List.prod_cons, Context.mul_left, Context.mul_right,
      List.flatMap_cons]
    cases b with
    | true =>
      have htf : (true == false) = false := rfl
      simp only [↓reduceIte, context_pow_left, context_pow_right, ihl, ihr, List.count_cons,
        beq_self_eq_true, htf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨trivial, ?_⟩
      rw [← listPow_append_add]; congr 1; ring
    | false =>
      have hft : (false == true) = false := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, context_pow_left, context_pow_right, ihl, ihr,
        hright, List.count_cons, beq_self_eq_true, hft, ↓reduceIte, Nat.add_zero]
      refine ⟨trivial, ?_⟩
      rw [← hright, ← listPow_append_add]; congr 1; ring

/-- Helper: context product along a reversed Boolean list of idempotent contexts `(c₁, c₂)` of
equal left parts. -/
private theorem list_prod_contexts_same_left {α : Type*} {V : VPAlphabet α}
    (c₁ c₂ : Context V) (hleft : c₁.left = c₂.left) (l : List Bool) :
    let C :=
      (l.reverse.map fun b => if b then c₁ ^ c₂.right.length else c₂ ^ c₁.right.length).prod
    C.left =
      listPow c₁.left (l.count true * c₂.right.length + l.count false * c₁.right.length) ∧
    C.right = l.flatMap (fun b =>
      if b then listPow c₁.right c₂.right.length else listPow c₂.right c₁.right.length) := by
  induction l with
  | nil => simp [listPow_zero]
  | cons b l ih =>
    obtain ⟨ihl, ihr⟩ := ih
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Context.mul_left, Context.mul_right, List.flatMap_cons]
    cases b with
    | true =>
      have htf : (true == false) = false := rfl
      simp only [↓reduceIte, context_pow_left, context_pow_right, ihl, ihr, List.count_cons,
        beq_self_eq_true, htf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨?_, trivial⟩
      rw [← listPow_append_add]; congr 1; ring
    | false =>
      have hft : (false == true) = false := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, context_pow_left, context_pow_right, ihl, ihr,
        hleft, List.count_cons, beq_self_eq_true, hft, ↓reduceIte, Nat.add_zero]
      refine ⟨?_, trivial⟩
      rw [← hleft, ← listPow_append_add]; congr 1; ring

private theorem heightDelta_listPow {α : Type*} (V : VPAlphabet α) (u : List α) (k : ℕ) :
    heightDelta V (listPow u k) = (k : ℤ) * heightDelta V u := by
  induction k with
  | zero => simp [listPow_zero, WellMatched.nil.heightDelta_eq_zero]
  | succ k ih =>
    rw [listPow_succ, heightDelta_append, ih]
    push_cast; ring

private theorem pow_idempotent_eq {M : Type*} [Monoid M] {e : M} (he : e * e = e) :
    ∀ k : ℕ, 0 < k → e ^ k = e
  | 0, hk => absurd hk (Nat.not_lt_zero 0)
  | 1, _ => pow_one e
  | k + 2, _ => by rw [pow_succ, pow_idempotent_eq he (k + 1) (Nat.succ_pos k), he]

private theorem list_prod_eq_idempotent {M : Type*} [Monoid M] {e : M} (he : e * e = e)
    (l : List M) (hne : l ≠ []) (hall : ∀ x ∈ l, x = e) : l.prod = e := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha : a = e := hall a List.mem_cons_self
    cases t with
    | nil => simpa using ha
    | cons b t =>
      rw [List.prod_cons, ha, ih (List.cons_ne_nil b t)
        (fun x hx => hall x (List.mem_cons_of_mem a hx)), he]

/-- Core reduction for Proposition `prop not wls` (`longversion.tex:3438`): if $L \subseteq
\Sigma^\triangle$ is not weakly length-synchronous, then $\mathsf{EQ} \le_{\mathrm{cd}} L$. -/
theorem eqLang_cdReduces_of_not_wls {α : Type*} {V : VPAlphabet α} {L : Language α}
    (Eα : AlphabetEncoding α) (hLwm : ∀ w ∈ L, WellMatched V w)
    (hnot : ¬ IsWeaklyLengthSynchronousVPL V L) :
    CDReduces boolEncoding Eα eqLang L := by
  classical
  rw [isWeaklyLengthSynchronousVPL_iff] at hnot
  push Not at hnot
  obtain ⟨e, hreach, hidem, c₁, hc₁, c₂, hc₂, hd₁, hd₂, hfail⟩ := hnot
  obtain ⟨r₀, g₀, hge_mem⟩ := hreach
  obtain ⟨w_e, hwe⟩ := (syntacticHom_surjective V L).1 r₀
  obtain ⟨χ, hχ⟩ := (syntacticHom_surjective V L).2 g₀
  obtain ⟨_, Frec, hFrec⟩ := syntacticHom_recognizes hLwm
  have hmem_of_e : ∀ c : Context V, (syntacticHom V L).toFunO c = e →
      (χ.apply (c.apply w_e)).val ∈ L := by
    intro c hce
    obtain ⟨wacc, hwaccL, hwacc_eq⟩ := hge_mem
    have heq : (syntacticHom V L).toFunR (χ.apply (c.apply w_e)) =
        (syntacticHom V L).toFunR wacc := by
      rw [← (syntacticHom V L).map_apply, ← (syntacticHom V L).map_apply,
        hχ, hce, hwe, hwacc_eq]
    rw [hFrec (χ.apply (c.apply w_e)), heq, ← hFrec wacc]
    exact hwaccL
  have hbase_mem : (χ.apply (c₁.apply w_e)).val ∈ L := hmem_of_e c₁ hc₁
  have hlen1 := c₁.lengths_pos_of_delta_pos hd₁
  have hlen2 := c₂.lengths_pos_of_delta_pos hd₂
  by_cases hcase : c₁.right = c₂.right ∧ c₁.left.length ≠ c₂.left.length
  · obtain ⟨hright, hne⟩ := hcase
    let u := c₁.left; let u' := c₂.left; let v := c₁.right
    let B := u.length * u'.length
    let hBool : Bool → List α := fun b =>
      if b then listPow u u'.length else listPow u' u.length
    have hBool_len : ∀ b : Bool, (hBool b).length = B := fun b => by
      cases b <;> simp [hBool, B, listPow_length, Nat.mul_comm]
    have hdv : heightDelta V v = -c₁.delta := by
      have h0 := c₁.wellMatched.heightDelta_eq_zero
      rw [heightDelta_append, ← Context.delta_eq] at h0; dsimp only [v]; omega
    have hd_eq : c₂.delta = c₁.delta := by
      have h0 := c₂.wellMatched.heightDelta_eq_zero
      rw [heightDelta_append, ← hright, hdv, ← Context.delta_eq] at h0; omega
    let baseW := (χ.apply (c₁.apply w_e)).val
    let M : ℕ → ℕ := fun r =>
      if r = 0 then baseW.length
      else χ.left.length + r * B + w_e.val.length +
        (r / 2) * (u.length + u'.length) * v.length + χ.right.length
    have hM : PolynomiallyBounded M := by
      refine polynomiallyBounded_iff_le.2 ⟨baseW.length + χ.left.length + B + w_e.val.length +
        (u.length + u'.length) * v.length + χ.right.length + 1, 1, fun r => ?_⟩
      dsimp only [M]; split_ifs with hr0
      · subst hr0; simp; omega
      · have hdiv : r / 2 ≤ r := Nat.div_le_self r 2
        have hmul1 : r / 2 * (u.length + u'.length) * v.length ≤
            r * ((u.length + u'.length) * v.length) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hdiv
        nlinarith
    refine CDReduces.of_localMap_guarded boolEncoding Eα (fun r => 2 ∣ r) M hM
      (fun r hodd w hw => by
        rw [mem_eqLang] at hw
        have hsum := count_false_add_count_true (List.ofFn w)
        rw [List.length_ofFn] at hsum
        exact hodd ⟨(List.ofFn w).count true, by omega⟩)
      (fun r heven => ?_)
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨fun j => .inr (baseW[j.val]'(by simp [M])), fun w => ?_⟩
      have hof : List.ofFn w = [] := by simp
      have hout : List.ofFn (fun j : Fin (M 0) => baseW[j.val]'(by simp [M])) =
          baseW := List.ext_getElem (by simp [M]) fun t _ _ => by simp
      rw [hof, mem_eqLang]
      dsimp only [Sum.elim, id]
      rw [hout]
      simp only [List.count_nil, true_iff]
      exact hbase_mem
    · obtain ⟨n, hn⟩ := heven
      have hn_pos : 0 < n := by omega
      have hr2 : r / 2 = n := by rw [hn]; omega
      let suff : List α := w_e.val ++ listPow v (n * (u.length + u'.length)) ++ χ.right
      have hM_eq : M r = χ.left.length + r * B + suff.length := by
        simp only [M, hr0, ↓reduceIte, hr2, suff, List.length_append, listPow_length]; omega
      let gen : Fin (M r) → (Fin r × (Bool → α)) ⊕ α := fun j =>
        if h1 : j.val < χ.left.length then .inr χ.left[j.val]
        else if h2 : j.val < χ.left.length + r * B then
          have hBpos : 0 < B := Nat.mul_pos hlen1.1 hlen2.1
          let off := j.val - χ.left.length
          let i : Fin r := ⟨off / B, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
          .inl (i, fun b => (hBool b)[off % B]'(by rw [hBool_len b]; exact Nat.mod_lt _ hBpos))
        else .inr (suff[j.val - (χ.left.length + r * B)]'(by omega))
      refine ⟨gen, fun w => ?_⟩
      have hout : List.ofFn (fun j : Fin (M r) => (gen j).elim (fun q => q.2 (w q.1)) id) =
          χ.left ++ (List.ofFn w).flatMap hBool ++ suff := by
        have hflat_len : ((List.ofFn w).flatMap hBool).length = r * B := by
          have : ∀ l : List Bool, (l.flatMap hBool).length = l.length * B := fun l => by
            induction l with
            | nil => simp
            | cons b l ih => simp [List.flatMap_cons, hBool_len b, ih, Nat.succ_mul, Nat.add_comm]
          simpa using this (List.ofFn w)
        have hflat_get : ∀ (l : List Bool) (i k : ℕ) (hi : i < l.length) (hk : k < B)
            (hidx : i * B + k < (l.flatMap hBool).length),
            (l.flatMap hBool)[i * B + k] = (hBool l[i])[k]'(by rw [hBool_len]; exact hk) := by
          intro l
          induction l with
          | nil => intro i _ hi; cases hi
          | cons b l ih =>
            intro i k hi hk hidx
            simp only [List.flatMap_cons]
            cases i with
            | zero =>
              simp only [zero_mul, zero_add, List.getElem_cons_zero]
              rw [List.getElem_append_left (by rw [hBool_len]; exact hk)]
            | succ i =>
              have hge : (hBool b).length ≤ (i + 1) * B + k := by
                rw [hBool_len, Nat.add_mul, one_mul]; omega
              rw [List.getElem_append_right hge]
              have hsub : (i + 1) * B + k - (hBool b).length = i * B + k := by
                rw [hBool_len, Nat.add_mul, one_mul]; omega
              have hidx' : i * B + k < (l.flatMap hBool).length := by
                simp only [List.flatMap_cons, List.length_append, hBool_len, Nat.add_mul,
                  one_mul] at hidx
                omega
              simpa only [hsub, List.getElem_cons_succ] using
                ih i k (Nat.lt_of_succ_lt_succ hi) hk hidx'
        refine List.ext_getElem (by simp [hM_eq, hflat_len, Nat.add_assoc]) fun t ht₁ ht₂ => ?_
        rw [List.getElem_ofFn]; dsimp only [gen]; split_ifs with h1 h2
        · dsimp only [Sum.elim, id]
          rw [List.getElem_append_left (by rw [List.length_append, hflat_len]; omega),
            List.getElem_append_left h1]
        · dsimp only [Sum.elim, id]
          rw [List.getElem_append_left (by rw [List.length_append, hflat_len]; omega),
            List.getElem_append_right (by omega)]
          have hBpos : 0 < B := Nat.mul_pos hlen1.1 hlen2.1
          have hoff : (t - χ.left.length) / B * B + (t - χ.left.length) % B =
              t - χ.left.length := by
            simpa [Nat.mul_comm] using Nat.div_add_mod (t - χ.left.length) B
          have hi : (t - χ.left.length) / B < (List.ofFn w).length := by
            rw [List.length_ofFn]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          have hg := hflat_get (List.ofFn w) ((t - χ.left.length) / B) ((t - χ.left.length) % B)
            hi (Nat.mod_lt _ hBpos) (by rw [hoff, hflat_len]; omega)
          simpa [hoff] using hg.symm
        · dsimp only [Sum.elim, id]
          conv_rhs =>
            rw [List.getElem_append_right (by rw [List.length_append, hflat_len]; omega)]
          simp only [List.length_append, hflat_len]
      rw [hout]
      have hsum0 := count_false_add_count_true (List.ofFn w)
      rw [List.length_ofFn] at hsum0
      have hsum : (List.ofFn w).count false + (List.ofFn w).count true = 2 * n := hsum0.trans hn
      constructor
      · intro heq
        rw [mem_eqLang] at heq
        have hk : (List.ofFn w).count true = n := by omega
        have hf : (List.ofFn w).count false = n := by omega
        let C : Context V :=
          ((List.ofFn w).map fun b => if b then c₁ ^ u'.length else c₂ ^ u.length).prod
        obtain ⟨hCl, hCr⟩ := list_prod_contexts_same_right c₁ c₂ hright (List.ofFn w)
        have hCr' : C.right = listPow v (n * (u.length + u'.length)) := by
          rw [hCr, hk, hf]; congr 1; ring
        have hCe : (syntacticHom V L).toFunO C = e := by
          rw [map_list_prod]
          refine list_prod_eq_idempotent hidem _ (by simp [hr0]) fun x hx => ?_
          simp only [List.mem_map] at hx
          obtain ⟨_, ⟨b, _, rfl⟩, rfl⟩ := hx
          cases b with
          | true =>
            simp only [↓reduceIte, map_pow, hc₁]
            exact pow_idempotent_eq hidem u'.length hlen2.1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, map_pow, hc₂]
            exact pow_idempotent_eq hidem u.length hlen1.1
        have hfull : χ.left ++ (List.ofFn w).flatMap hBool ++ suff =
            (χ.apply (C.apply w_e)).val := by
          simp only [suff, Context.apply_val, hCr', List.append_assoc]
          have hCl' : (List.ofFn w).flatMap hBool = C.left := hCl.symm
          rw [hCl']
        rw [hfull]
        exact hmem_of_e C hCe
      · intro hmem
        have hwm := hLwm _ hmem
        have hhd0 := hwm.heightDelta_eq_zero
        have hhd_fm : ∀ l : List Bool, heightDelta V (l.flatMap hBool) =
            ((l.count true : ℤ) * u'.length + (l.count false : ℤ) * u.length) * c₁.delta := by
          intro l
          induction l with
          | nil => simp [WellMatched.nil.heightDelta_eq_zero]
          | cons b l ih =>
            simp only [List.flatMap_cons, heightDelta_append, ih]
            cases b with
            | true =>
              have htf : (true == false) = false := rfl
              simp only [hBool, ↓reduceIte, heightDelta_listPow, List.count_cons,
                beq_self_eq_true, htf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              have hu_d : heightDelta V u = c₁.delta := (Context.delta_eq c₁).symm
              rw [hu_d]; push_cast; ring
            | false =>
              have hft : (false == true) = false := rfl
              simp only [hBool, Bool.false_eq_true, ↓reduceIte, heightDelta_listPow,
                List.count_cons, beq_self_eq_true, hft, ↓reduceIte, Nat.add_zero]
              have hu'_d : heightDelta V u' = c₁.delta := (Context.delta_eq c₂).symm.trans hd_eq
              rw [hu'_d]; push_cast; ring
        have hχ0 := χ.wellMatched.heightDelta_eq_zero
        rw [heightDelta_append] at hχ0
        simp only [suff, heightDelta_append, hhd_fm, w_e.prop.heightDelta_eq_zero,
          heightDelta_listPow, hdv] at hhd0
        have hfac : ((List.ofFn w).count true - (n : ℤ)) *
            ((u'.length : ℤ) - u.length) * c₁.delta = 0 := by
          have hsumZ : ((List.ofFn w).count false : ℤ) + (List.ofFn w).count true = 2 * n := by
            exact_mod_cast hsum
          have hsub : ((List.ofFn w).count false : ℤ) = 2 * n - (List.ofFn w).count true := by
            linarith
          rw [hsub] at hhd0
          push_cast at hhd0
          have hring : ((List.ofFn w).count true - (n : ℤ)) *
              ((u'.length : ℤ) - u.length) * c₁.delta =
              (heightDelta V χ.left +
                ((List.ofFn w).count true * u'.length +
                  (2 * n - (List.ofFn w).count true) * u.length) * c₁.delta +
                (0 + (n : ℤ) * (u.length + u'.length) * -c₁.delta + heightDelta V χ.right)) -
              (heightDelta V χ.left + heightDelta V χ.right) := by ring
          rw [hring, hhd0, hχ0, sub_self]
        have hnz1 : (c₁.delta : ℤ) ≠ 0 := ne_of_gt hd₁
        have hnz2 : ((u'.length : ℤ) - u.length) ≠ 0 := by
          intro h; apply hne; dsimp only [u, u'] at h; omega
        rcases mul_eq_zero.mp hfac with h1 | h2
        · rcases mul_eq_zero.mp h1 with hkn | huu
          · rw [mem_eqLang]; omega
          · exact absurd huu hnz2
        · exact absurd h2 hnz1
  · -- Symmetric case: `c₁.left = c₂.left` and `c₁.right.length ≠ c₂.right.length`
    have hleft_ne : c₁.left = c₂.left ∧ c₁.right.length ≠ c₂.right.length := by
      by_contra h
      exact hcase (hfail fun hl => by by_contra hne; exact h ⟨hl, hne⟩)
    obtain ⟨hleft, hne⟩ := hleft_ne
    let u := c₁.left; let v := c₁.right; let v' := c₂.right
    let B := v.length * v'.length
    let hBool : Bool → List α := fun b =>
      if b then listPow v v'.length else listPow v' v.length
    have hBool_len : ∀ b : Bool, (hBool b).length = B := fun b => by
      cases b <;> simp [hBool, B, listPow_length, Nat.mul_comm]
    have hdv : heightDelta V v = -c₁.delta := by
      have h0 := c₁.wellMatched.heightDelta_eq_zero
      rw [heightDelta_append, ← Context.delta_eq] at h0; dsimp only [v]; omega
    have hdv' : heightDelta V v' = -c₁.delta := by
      have h0 := c₂.wellMatched.heightDelta_eq_zero
      rw [heightDelta_append, ← hleft, ← Context.delta_eq] at h0; dsimp only [v']; omega
    let baseW := (χ.apply (c₁.apply w_e)).val
    let M : ℕ → ℕ := fun r =>
      if r = 0 then baseW.length
      else χ.left.length + (r / 2) * (v.length + v'.length) * u.length +
        w_e.val.length + r * B + χ.right.length
    have hM : PolynomiallyBounded M := by
      refine polynomiallyBounded_iff_le.2 ⟨baseW.length + χ.left.length +
        (v.length + v'.length) * u.length + w_e.val.length + B + χ.right.length + 1, 1,
        fun r => ?_⟩
      dsimp only [M]; split_ifs with hr0
      · subst hr0; simp; omega
      · have hdiv : r / 2 ≤ r := Nat.div_le_self r 2
        have hmul1 : r / 2 * (v.length + v'.length) * u.length ≤
            r * ((v.length + v'.length) * u.length) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hdiv
        nlinarith
    refine CDReduces.of_localMap_guarded boolEncoding Eα (fun r => 2 ∣ r) M hM
      (fun r hodd w hw => by
        rw [mem_eqLang] at hw
        have hsum := count_false_add_count_true (List.ofFn w)
        rw [List.length_ofFn] at hsum
        exact hodd ⟨(List.ofFn w).count true, by omega⟩)
      (fun r heven => ?_)
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨fun j => .inr (baseW[j.val]'(by simp [M])), fun w => ?_⟩
      have hof : List.ofFn w = [] := by simp
      have hout : List.ofFn (fun j : Fin (M 0) => baseW[j.val]'(by simp [M])) =
          baseW := List.ext_getElem (by simp [M]) fun t _ _ => by simp
      rw [hof, mem_eqLang]
      dsimp only [Sum.elim, id]
      rw [hout]
      simp only [List.count_nil, true_iff]
      exact hbase_mem
    · obtain ⟨n, hn⟩ := heven
      have hn_pos : 0 < n := by omega
      have hr2 : r / 2 = n := by rw [hn]; omega
      let pref : List α := χ.left ++ listPow u (n * (v.length + v'.length)) ++ w_e.val
      have hM_eq : M r = pref.length + r * B + χ.right.length := by
        simp only [M, hr0, ↓reduceIte, hr2, pref, List.length_append, listPow_length]
      let gen : Fin (M r) → (Fin r × (Bool → α)) ⊕ α := fun j =>
        if h1 : j.val < pref.length then .inr pref[j.val]
        else if h2 : j.val < pref.length + r * B then
          have hBpos : 0 < B := Nat.mul_pos hlen1.2 hlen2.2
          let off := j.val - pref.length
          let i : Fin r := ⟨off / B, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
          .inl (i, fun b => (hBool b)[off % B]'(by rw [hBool_len b]; exact Nat.mod_lt _ hBpos))
        else .inr (χ.right[j.val - (pref.length + r * B)]'(by omega))
      refine ⟨gen, fun w => ?_⟩
      have hout : List.ofFn (fun j : Fin (M r) => (gen j).elim (fun q => q.2 (w q.1)) id) =
          pref ++ (List.ofFn w).flatMap hBool ++ χ.right := by
        have hflat_len : ((List.ofFn w).flatMap hBool).length = r * B := by
          have : ∀ l : List Bool, (l.flatMap hBool).length = l.length * B := fun l => by
            induction l with
            | nil => simp
            | cons b l ih => simp [List.flatMap_cons, hBool_len b, ih, Nat.succ_mul, Nat.add_comm]
          simpa using this (List.ofFn w)
        have hflat_get : ∀ (l : List Bool) (i k : ℕ) (hi : i < l.length) (hk : k < B)
            (hidx : i * B + k < (l.flatMap hBool).length),
            (l.flatMap hBool)[i * B + k] = (hBool l[i])[k]'(by rw [hBool_len]; exact hk) := by
          intro l
          induction l with
          | nil => intro i _ hi; cases hi
          | cons b l ih =>
            intro i k hi hk hidx
            simp only [List.flatMap_cons]
            cases i with
            | zero =>
              simp only [zero_mul, zero_add, List.getElem_cons_zero]
              rw [List.getElem_append_left (by rw [hBool_len]; exact hk)]
            | succ i =>
              have hge : (hBool b).length ≤ (i + 1) * B + k := by
                rw [hBool_len, Nat.add_mul, one_mul]; omega
              rw [List.getElem_append_right hge]
              have hsub : (i + 1) * B + k - (hBool b).length = i * B + k := by
                rw [hBool_len, Nat.add_mul, one_mul]; omega
              have hidx' : i * B + k < (l.flatMap hBool).length := by
                simp only [List.flatMap_cons, List.length_append, hBool_len, Nat.add_mul,
                  one_mul] at hidx
                omega
              simpa only [hsub, List.getElem_cons_succ] using
                ih i k (Nat.lt_of_succ_lt_succ hi) hk hidx'
        refine List.ext_getElem (by simp [hM_eq, hflat_len, Nat.add_assoc]) fun t ht₁ ht₂ => ?_
        rw [List.getElem_ofFn]; dsimp only [gen]; split_ifs with h1 h2
        · dsimp only [Sum.elim, id]
          conv_rhs =>
            rw [List.getElem_append_left (by rw [List.length_append, hflat_len]; omega),
              List.getElem_append_left h1]
        · dsimp only [Sum.elim, id]
          conv_rhs =>
            rw [List.getElem_append_left (by rw [List.length_append, hflat_len]; omega),
              List.getElem_append_right (by omega)]
          have hBpos : 0 < B := Nat.mul_pos hlen1.2 hlen2.2
          have hoff : (t - pref.length) / B * B + (t - pref.length) % B = t - pref.length := by
            simpa [Nat.mul_comm] using Nat.div_add_mod (t - pref.length) B
          have hi : (t - pref.length) / B < (List.ofFn w).length := by
            rw [List.length_ofFn]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          have hg := hflat_get (List.ofFn w) ((t - pref.length) / B) ((t - pref.length) % B)
            hi (Nat.mod_lt _ hBpos) (by rw [hoff, hflat_len]; omega)
          simpa [hoff] using hg.symm
        · dsimp only [Sum.elim, id]
          conv_rhs =>
            rw [List.getElem_append_right (by rw [List.length_append, hflat_len]; omega)]
          simp only [List.length_append, hflat_len]
      rw [hout]
      have hsum0 := count_false_add_count_true (List.ofFn w)
      rw [List.length_ofFn] at hsum0
      have hsum : (List.ofFn w).count false + (List.ofFn w).count true = 2 * n := hsum0.trans hn
      constructor
      · intro heq
        rw [mem_eqLang] at heq
        have hk : (List.ofFn w).count true = n := by omega
        have hf : (List.ofFn w).count false = n := by omega
        let C : Context V :=
          ((List.ofFn w).reverse.map fun b => if b then c₁ ^ v'.length else c₂ ^ v.length).prod
        obtain ⟨hCl, hCr⟩ := list_prod_contexts_same_left c₁ c₂ hleft (List.ofFn w)
        have hCl' : C.left = listPow u (n * (v.length + v'.length)) := by
          rw [hCl, hk, hf]; congr 1; ring
        have hCe : (syntacticHom V L).toFunO C = e := by
          rw [map_list_prod]
          refine list_prod_eq_idempotent hidem _ (by simp [hr0]) fun x hx => ?_
          simp only [List.mem_map] at hx
          obtain ⟨_, ⟨b, _, rfl⟩, rfl⟩ := hx
          cases b with
          | true =>
            simp only [↓reduceIte, map_pow, hc₁]
            exact pow_idempotent_eq hidem v'.length hlen2.2
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, map_pow, hc₂]
            exact pow_idempotent_eq hidem v.length hlen1.2
        have hfull : pref ++ (List.ofFn w).flatMap hBool ++ χ.right =
            (χ.apply (C.apply w_e)).val := by
          simp only [pref, Context.apply_val, hCl', List.append_assoc]
          have hCr' : (List.ofFn w).flatMap hBool = C.right := hCr.symm
          rw [hCr']
        rw [hfull]
        exact hmem_of_e C hCe
      · intro hmem
        have hwm := hLwm _ hmem
        have hhd0 := hwm.heightDelta_eq_zero
        have hhd_fm : ∀ l : List Bool, heightDelta V (l.flatMap hBool) =
            -((l.count true : ℤ) * v'.length +
              (l.count false : ℤ) * v.length) * c₁.delta := by
          intro l
          induction l with
          | nil => simp [WellMatched.nil.heightDelta_eq_zero]
          | cons b l ih =>
            simp only [List.flatMap_cons, heightDelta_append, ih]
            cases b with
            | true =>
              have htf : (true == false) = false := rfl
              simp only [hBool, ↓reduceIte, heightDelta_listPow, hdv, List.count_cons,
                beq_self_eq_true, htf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              push_cast; ring
            | false =>
              have hft : (false == true) = false := rfl
              simp only [hBool, Bool.false_eq_true, ↓reduceIte, heightDelta_listPow, hdv',
                List.count_cons, beq_self_eq_true, hft, ↓reduceIte, Nat.add_zero]
              push_cast; ring
        have hχ0 := χ.wellMatched.heightDelta_eq_zero
        rw [heightDelta_append] at hχ0
        simp only [pref, heightDelta_append, hhd_fm, w_e.prop.heightDelta_eq_zero,
          heightDelta_listPow] at hhd0
        have hu_d : heightDelta V u = c₁.delta := (Context.delta_eq c₁).symm
        rw [hu_d] at hhd0
        have hfac : ((List.ofFn w).count true - (n : ℤ)) *
            ((v'.length : ℤ) - v.length) * c₁.delta = 0 := by
          have hsumZ : ((List.ofFn w).count false : ℤ) + (List.ofFn w).count true = 2 * n := by
            exact_mod_cast hsum
          have hsub : ((List.ofFn w).count false : ℤ) = 2 * n - (List.ofFn w).count true := by
            linarith
          rw [hsub] at hhd0
          push_cast at hhd0
          have hring : ((List.ofFn w).count true - (n : ℤ)) *
              ((v'.length : ℤ) - v.length) * c₁.delta =
              (heightDelta V χ.left + heightDelta V χ.right) -
              (heightDelta V χ.left + (n : ℤ) * (v.length + v'.length) * c₁.delta + 0 +
                -((List.ofFn w).count true * v'.length +
                  (2 * n - (List.ofFn w).count true) * v.length) * c₁.delta +
                heightDelta V χ.right) := by ring
          rw [hring, hhd0, hχ0, sub_self]
        have hnz1 : (c₁.delta : ℤ) ≠ 0 := ne_of_gt hd₁
        have hnz2 : ((v'.length : ℤ) - v.length) ≠ 0 := by
          intro h; apply hne; dsimp only [v, v'] at h; omega
        rcases mul_eq_zero.mp hfac with h1 | h2
        · rcases mul_eq_zero.mp h1 with hkn | hvv
          · rw [mem_eqLang]; omega
          · exact absurd hvv hnz2
        · exact absurd h2 hnz1

/-- Proposition `prop not wls` (`longversion.tex:3438`): if $L \subseteq \Sigma^\triangle$ is not
weakly length-synchronous, then $L$ is `TC0Poly`-hard under constant-depth reductions (and in
particular $\mathsf{MOD}_m \le_{\mathrm{cd}} L$ for all $m \ge 2$, $L \notin \mathsf{AC}^0$). -/
theorem prop_not_wls {α : Type*} {V : VPAlphabet α} {L : Language α}
    (Eα : AlphabetEncoding α) (hLwm : ∀ w ∈ L, WellMatched V w)
    (hnot : ¬ IsWeaklyLengthSynchronousVPL V L) :
    (∀ A ∈ TC0Poly, CDReducesBool A (encodeLang Eα L)) ∧
    (∀ m : ℕ, 2 ≤ m → CDReduces boolEncoding Eα (modLang m) L) ∧
    ¬ InAC0 Eα L := by
  have heq := eqLang_cdReduces_of_not_wls Eα hLwm hnot
  have heqBool : CDReducesBool eqLang (encodeLang Eα L) := by
    simpa [cdReduces_iff, encodeLang_boolEncoding] using heq
  refine ⟨fun A hA => (eqLang_TC0Poly_complete.2 A hA).trans heqBool,
    fun m _ => by
      simpa [cdReduces_iff,
        encodeLang_boolEncoding] using (modLang_cdReduces_eqLang m).trans heqBool,
    fun hAC0 => modLang_not_inAC0 (by omega : 2 ≤ 2)
      ((modLang_cdReduces_eqLang 2).trans heqBool |>.mem_AC0 hAC0)⟩


end Papers.arxiv_2302_13116
