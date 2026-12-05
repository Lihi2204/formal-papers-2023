module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, "Conway and Doyle Can Divide
   by Three, But I Can't", arXiv:2309.11634, https://arxiv.org/abs/2309.11634, DOI:
   https://doi.org/10.1007/s00283-023-10296-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11634.SymmetricModel
public import Papers.arxiv_2309_11634.ZFSentences
public import Papers.arxiv_2309_11634.ZFRecursion
public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.Basic

/-!
# Independence of Countable Choice for Size $n$ and Weak-Implies-Strong Divisibility

Construction of the generic $n$-socks bundle (`bundleName n`, `unionName n`) inside the
hereditarily symmetric submodel `symSubmodel n M₀ G` over Cohen's $n$-socks forcing poset
(`cohenSocksPoset n`), proving for every $n > 1$:

1. Failure of countable choice for families of $n$-element sets in `symSubmodel n M₀ G`
   (`not_countableChoiceForSize_symSubmodel`) and unprovability in $\mathrm{ZF}$
   (`not_provable_countableChoiceForSize`).
2. Weak $n$-divisibility (`isWeaklyDivisibleM_unionName_symSubmodel`) alongside failure of strong
   $n$-divisibility (`not_isStronglyDivisibleM_unionName_symSubmodel`) for the union of the generic
   $n$-socks bundle, establishing independence of the Herrlich–Tachtsis divisibility implication
   (`not_provable_weakImpStrongDivisible`, `not_provable_strongIffWeakDivisible`).

## Source correspondence
- `conway_dividing.tex`: §2 `thm-sock_division` (lines 111–114)
  and §3 Herrlich–Tachtsis remark (lines 268–273).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_11634

open FirstOrder FirstOrder.Language
open ZFClass (StDef pair_left_mem pair_right_mem)

/-! ### 1. Generic Socks Names and Definable `M₀`-Membership -/

/-- Forcing name for the `r`-th Cohen real of the `k`-th sock in the `i`-th pair. -/
noncomputable def realName (n i : ℕ) (k : Fin n) (r : ℕ) : ZFSet.{0} :=
  ZFSet.iUnion fun m : ℕ ↦
    {ZFSet.pair (ZFSet.checkName cohenSocksOne (natZF m)) {ZFSet.pair (sockIdx4 i k r m) (natZF 1)}}

/-- Forcing name for the `k`-th sock of the `i`-th pair (`{realName n i k r | r ∈ ω}`). -/
noncomputable def sockName (n i : ℕ) (k : Fin n) : ZFSet.{0} :=
  ZFSet.iUnion fun r : ℕ ↦ {ZFSet.pair (realName n i k r) cohenSocksOne}

/-- Forcing name for the `i`-th `n`-tuple of socks (`{sockName n i k | k : Fin n}`). -/
noncomputable def pairName (n i : ℕ) : ZFSet.{0} :=
  ZFSet.iUnion fun k : Fin n ↦ {ZFSet.pair (sockName n i k) cohenSocksOne}

/-- Forcing name for the indexed generic $n$-socks bundle `i ↦ pairName n i` over `ω`. -/
noncomputable def bundleName (n : ℕ) : ZFSet.{0} := ZFSet.iUnion fun i : ℕ ↦
  {ZFSet.pair (ZFSet.stPairNm cohenSocksOne (ZFSet.checkName cohenSocksOne (natZF i))
    (pairName n i)) cohenSocksOne}

/-- Forcing name for the total union `⋃_{i ∈ ω} pairName n i` of all generic socks. -/
noncomputable def unionName (n : ℕ) : ZFSet.{0} :=
  ZFSet.iUnion fun t : ℕ × Fin n ↦ {ZFSet.pair (sockName n t.1 t.2) cohenSocksOne}

/-- Forcing name for the canonical enumeration `k ↦ sockName n i k` of the `i`-th fiber. -/
noncomputable def fiberEnumName (n i : ℕ) : ZFSet.{0} := ZFSet.iUnion fun k : Fin n ↦
  {ZFSet.pair (ZFSet.stPairNm cohenSocksOne (ZFSet.checkName cohenSocksOne (natZF k.1))
    (sockName n i k)) cohenSocksOne}

@[simp] theorem mem_realName_iff {n i : ℕ} {k : Fin n} {r : ℕ} {z : ZFSet.{0}} :
    z ∈ realName n i k r ↔ ∃ m : ℕ, z = ZFSet.pair (ZFSet.checkName cohenSocksOne (natZF m))
      {ZFSet.pair (sockIdx4 i k r m) (natZF 1)} := by
  rw [realName, ZFSet.mem_iUnion]; simp only [ZFSet.mem_singleton]

@[simp] theorem mem_sockName_iff {n i : ℕ} {k : Fin n} {z : ZFSet.{0}} :
    z ∈ sockName n i k ↔ ∃ r : ℕ, z = ZFSet.pair (realName n i k r) cohenSocksOne := by
  rw [sockName, ZFSet.mem_iUnion]; simp only [ZFSet.mem_singleton]

@[simp] theorem mem_pairName_iff {n i : ℕ} {z : ZFSet.{0}} :
    z ∈ pairName n i ↔ ∃ k : Fin n, z = ZFSet.pair (sockName n i k) cohenSocksOne := by
  rw [pairName, ZFSet.mem_iUnion]; simp only [ZFSet.mem_singleton]

@[simp] theorem mem_bundleName_iff {n : ℕ} {z : ZFSet.{0}} :
    z ∈ bundleName n ↔ ∃ i : ℕ, z = ZFSet.pair (ZFSet.stPairNm cohenSocksOne
      (ZFSet.checkName cohenSocksOne (natZF i)) (pairName n i)) cohenSocksOne := by
  rw [bundleName, ZFSet.mem_iUnion]; simp only [ZFSet.mem_singleton]

@[simp] theorem mem_unionName_iff {n : ℕ} {z : ZFSet.{0}} :
    z ∈ unionName n ↔ ∃ (i : ℕ) (k : Fin n), z = ZFSet.pair (sockName n i k) cohenSocksOne := by
  rw [unionName, ZFSet.mem_iUnion]; exact ⟨fun ⟨t, h⟩ ↦ ⟨t.1, t.2, ZFSet.mem_singleton.mp h⟩,
    fun ⟨i, k, h⟩ ↦ ⟨(i, k), ZFSet.mem_singleton.mpr h⟩⟩

@[simp] theorem mem_fiberEnumName_iff {n i : ℕ} {z : ZFSet.{0}} :
    z ∈ fiberEnumName n i ↔ ∃ k : Fin n, z = ZFSet.pair (ZFSet.stPairNm cohenSocksOne
      (ZFSet.checkName cohenSocksOne (natZF k.1)) (sockName n i k)) cohenSocksOne := by
  rw [fiberEnumName, ZFSet.mem_iUnion]; simp only [ZFSet.mem_singleton]

private noncomputable def checkOmegaGraph : ZFSet.{0} :=
  ZFSet.iUnion fun m : ℕ ↦ {ZFSet.pair (natZF m) (ZFSet.checkName cohenSocksOne (natZF m))}

private noncomputable def realNameOfIdx3 (u₃ : ZFSet.{0}) : ZFSet.{0} := ZFSet.iUnion fun m : ℕ ↦
  {ZFSet.pair (ZFSet.checkName cohenSocksOne (natZF m))
    {ZFSet.pair (ZFSet.pair u₃ (natZF m)) (natZF 1)}}

private noncomputable def realNameGraph (n : ℕ) : ZFSet.{0} := ZFSet.iUnion
  fun t : ℕ × Fin n × ℕ ↦ {ZFSet.pair (sockIdx3 t.1 t.2.1 t.2.2) (realName n t.1 t.2.1 t.2.2)}

private noncomputable def sockNameGraph (n : ℕ) : ZFSet.{0} := ZFSet.iUnion
  fun t : ℕ × Fin n ↦ {ZFSet.pair (ZFSet.pair (natZF t.1) (natZF t.2.1)) (sockName n t.1 t.2)}

private noncomputable def pairNameGraph (n : ℕ) : ZFSet.{0} :=
  ZFSet.iUnion fun i : ℕ ↦ {ZFSet.pair (natZF i) (pairName n i)}

private lemma mem_checkOmegaGraph_iff {z : ZFSet.{0}} : z ∈ checkOmegaGraph ↔
    ∃ m : ℕ, z = ZFSet.pair (natZF m) (ZFSet.checkName cohenSocksOne (natZF m)) := by
  rw [checkOmegaGraph, ZFSet.mem_iUnion]; simp only [ZFSet.mem_singleton]

private lemma mem_realNameOfIdx3_iff {u₃ z : ZFSet.{0}} : z ∈ realNameOfIdx3 u₃ ↔
    ∃ m : ℕ, z = ZFSet.pair (ZFSet.checkName cohenSocksOne (natZF m))
      {ZFSet.pair (ZFSet.pair u₃ (natZF m)) (natZF 1)} := by
  rw [realNameOfIdx3, ZFSet.mem_iUnion]; simp only [ZFSet.mem_singleton]

private lemma mem_realNameGraph_iff {n : ℕ} {z : ZFSet.{0}} : z ∈ realNameGraph n ↔
    ∃ (i : ℕ) (k : Fin n) (r : ℕ), z = ZFSet.pair (sockIdx3 i k r) (realName n i k r) := by
  rw [realNameGraph, ZFSet.mem_iUnion]; exact ⟨fun ⟨t, h⟩ ↦ ⟨t.1, t.2.1, t.2.2,
    ZFSet.mem_singleton.mp h⟩, fun ⟨i, k, r, h⟩ ↦ ⟨(i, k, r), ZFSet.mem_singleton.mpr h⟩⟩

private lemma mem_sockNameGraph_iff {n : ℕ} {z : ZFSet.{0}} : z ∈ sockNameGraph n ↔
    ∃ (i : ℕ) (k : Fin n), z = ZFSet.pair (ZFSet.pair (natZF i) (natZF k.1)) (sockName n i k) := by
  rw [sockNameGraph, ZFSet.mem_iUnion]; exact ⟨fun ⟨t, h⟩ ↦ ⟨t.1, t.2, ZFSet.mem_singleton.mp h⟩,
    fun ⟨i, k, h⟩ ↦ ⟨(i, k), ZFSet.mem_singleton.mpr h⟩⟩

private lemma mem_pairNameGraph_iff {n : ℕ} {z : ZFSet.{0}} :
    z ∈ pairNameGraph n ↔ ∃ i : ℕ, z = ZFSet.pair (natZF i) (pairName n i) := by
  rw [pairNameGraph, ZFSet.mem_iUnion]; simp only [ZFSet.mem_singleton]

private lemma realName_eq_realNameOfIdx3 (n i : ℕ) (k : Fin n) (r : ℕ) :
    realName n i k r = realNameOfIdx3 (sockIdx3 i k r) := by
  ext z; simp only [mem_realName_iff, mem_realNameOfIdx3_iff, sockIdx4_def]

private lemma stPairNm_mem {M₀ : ZFClass.{0}} (hrud : M₀.IsRudimentaryClosed)
    {one σ τ : ZFSet.{0}} (hone : one ∈ M₀) (hσ : σ ∈ M₀) (hτ : τ ∈ M₀) :
    ZFSet.stPairNm one σ τ ∈ M₀ := by
  rw [ZFSet.pairName_def, ZFSet.upairName_def, ZFSet.upairName_def, ZFSet.upairName_def]
  exact hrud.upair_mem
    (hrud.pair_mem (hrud.upair_mem (hrud.pair_mem hσ hone) (hrud.pair_mem hσ hone)) hone)
    (hrud.pair_mem (hrud.upair_mem (hrud.pair_mem hσ hone) (hrud.pair_mem hτ hone)) hone)

private lemma isDef_upairName_fixed {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (oneM : M₀) :
    M₀.StDef 3 (fun xs ↦ (xs 2).1 = ZFSet.upairName oneM.1 (xs 0).1 (xs 1).1) := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  refine StDef.congr (fun xs ↦ ?_) <| StDef.ex (StDef.ex (
    ((((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).fix oneM).relabel ![2, 1]).and <|
    ((((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).fix oneM).relabel ![3, 0]).and
    ((ZFClass.isDef_isUpair htr).relabel ![1, 0, 4])))
  simp only [ZFSet.upairName_def, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (xs 0).2 oneM.2⟩, ⟨_, hrud.pair_mem (xs 1).2 oneM.2⟩,
    rfl, rfl, h⟩, fun ⟨_, _, hp, hq, h⟩ ↦ h.trans (by rw [hp, hq])⟩

private lemma isDef_stPairNm_fixed {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (oneM : M₀) :
    M₀.StDef 3 (fun xs ↦ (xs 2).1 = ZFSet.stPairNm oneM.1 (xs 0).1 (xs 1).1) := by
  let hrud := hZF.isRudimentaryClosed; have hu := isDef_upairName_fixed hZF oneM
  refine StDef.congr (fun xs ↦ ?_) <| StDef.ex (StDef.ex (
    (hu.relabel ![2, 2, 1]).and <| (hu.relabel ![2, 3, 0]).and (hu.relabel ![1, 0, 4])))
  simp only [ZFSet.pairName_def, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h1 := hrud.pair_mem (xs 0).2 oneM.2; have h2 := hrud.pair_mem (xs 1).2 oneM.2
  exact ⟨fun h ↦ ⟨⟨_, hrud.upair_mem h1 h1⟩, ⟨_, hrud.upair_mem h1 h2⟩, rfl, rfl, h⟩,
    fun ⟨_, _, h1, h2, h⟩ ↦ h.trans (by rw [h1, h2])⟩

private lemma set_mem_of_stDef_map {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {A target : ZFSet.{0}} (hA : A ∈ M₀)
    {P : M₀ → M₀ → Prop} (hDef : M₀.StDef 2 fun xs ↦ P (xs 0) (xs 1))
    (huniq : ∀ x : M₀, x.1 ∈ A → ∃! z : M₀, P x z)
    (hFwd : ∀ x z : M₀, x.1 ∈ A → P x z → z.1 ∈ target)
    (hBwd : ∀ w ∈ target, ∃ x : M₀, x.1 ∈ A ∧ ∀ z : M₀, P x z → z.1 = w) : target ∈ M₀ := by
  obtain ⟨b, hbM, hb⟩ := hDef.replacement hZF.satisfiesReplacement hA huniq
  refine (ZFSet.ext fun w ↦ (hb w).trans ⟨fun ⟨hw, x, hx, hP⟩ ↦ hFwd x ⟨w, hw⟩ hx hP,
    fun hw ↦ ?_⟩) ▸ hbM
  obtain ⟨x, hx, hEq⟩ := hBwd w hw; obtain ⟨z, hz, _⟩ := huniq x hx
  obtain rfl := hEq z hz; exact ⟨z.2, x, hx, hz⟩

private lemma set_mem_of_stDef_uniq {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {A target : ZFSet.{0}} (hA : A ∈ M₀)
    {P : M₀ → M₀ → Prop} (hDef : M₀.StDef 2 fun xs ↦ P (xs 0) (xs 1))
    {f : ZFSet.{0} → ZFSet.{0}}
    (hEx : ∀ x : M₀, x.1 ∈ A → ∃ z : M₀, P x z ∧ z.1 = f x.1)
    (hUniq : ∀ x z : M₀, x.1 ∈ A → P x z → z.1 = f x.1)
    (hTgt : ∀ w, w ∈ target ↔ ∃ x ∈ A, w = f x) : target ∈ M₀ :=
  set_mem_of_stDef_map hZF hA hDef (fun x hx ↦ let ⟨z, hz, hzx⟩ := hEx x hx
      ⟨z, hz, fun z' hz' ↦ Subtype.ext ((hUniq x z' hx hz').trans hzx.symm)⟩)
    (fun x z hx hP ↦ (hTgt z.1).mpr ⟨x.1, hx, hUniq x z hx hP⟩)
    fun w hw ↦ let ⟨x, hx, hEq⟩ := (hTgt w).mp hw
      ⟨⟨x, hZF.isTransitiveClass.mem_of_mem hA hx⟩, hx, fun z hz ↦ (hUniq _ z hx hz).trans hEq.symm⟩

private lemma graph_mem_of_fiber {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {dom target : ZFSet.{0}} (hdom : dom ∈ M₀) {F : ZFSet.{0} → ZFSet.{0}}
    (hFmem : ∀ x ∈ dom, F x ∈ M₀)
    {Q : M₀ → M₀ → Prop} (hQDef : M₀.StDef 2 fun xs ↦ Q (xs 0) (xs 1))
    (hQiff : ∀ x : M₀, x.1 ∈ dom → ∀ w : M₀, Q x w ↔ w.1 ∈ F x.1)
    (hTgt : ∀ w, w ∈ target ↔ ∃ x ∈ dom, w = ZFSet.pair x (F x)) : target ∈ M₀ := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let IsF (x fn : M₀) : Prop := ∀ w : M₀, w.1 ∈ fn.1 ↔ Q x w
  have hIsFDef : M₀.StDef 2 (fun xs ↦ IsF (xs 0) (xs 1)) := StDef.congr (fun xs ↦ by
      simp only [IsF, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <| StDef.all ((StDef.of_mem 0 2).iff (hQDef.relabel ![1, 0]))
  have hIsF_iff {x : M₀} (hx : x.1 ∈ dom) (fn : M₀) : IsF x fn ↔ fn.1 = F x.1 :=
    ⟨fun h ↦ ZFSet.ext fun w ↦
       ⟨fun hw ↦ (hQiff x hx ⟨w, htr.mem_of_mem fn.2 hw⟩).mp
          ((h ⟨w, htr.mem_of_mem fn.2 hw⟩).mp hw),
        fun hw ↦ (h ⟨w, htr.mem_of_mem (hFmem x.1 hx) hw⟩).mpr
          ((hQiff x hx ⟨w, htr.mem_of_mem (hFmem x.1 hx) hw⟩).mpr hw)⟩,
     fun h w ↦ by rw [h]; exact (hQiff x hx w).symm⟩
  let P : M₀ → M₀ → Prop := fun x z ↦ ∃ fn : M₀, IsF x fn ∧ z.1 = ZFSet.pair x.1 fn.1
  have hPDef : M₀.StDef 2 (fun xs ↦ P (xs 0) (xs 1)) := StDef.congr (fun xs ↦ by
      simp only [P, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      StDef.ex ((hIsFDef.relabel ![1, 0]).and ((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]))
  refine set_mem_of_stDef_uniq hZF hdom hPDef (fun x hx ↦ ?_)
    (fun x z hx ⟨fn, h1, h2⟩ ↦ h2.trans (by rw [(hIsF_iff hx fn).mp h1])) hTgt
  have hfx := hFmem x.1 hx
  exact ⟨⟨_, hrud.pair_mem x.2 hfx⟩, ⟨⟨_, hfx⟩, (hIsF_iff hx ⟨_, hfx⟩).mpr rfl, rfl⟩, rfl⟩

private lemma checkOmegaGraph_uniq {m c : ZFSet.{0}} (h : ZFSet.pair m c ∈ checkOmegaGraph) :
    c = ZFSet.checkName cohenSocksOne m := by
  obtain ⟨k, hk⟩ := mem_checkOmegaGraph_iff.mp h; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hk; rfl

private lemma sockNameGraph_uniq {n i : ℕ} {k : Fin n} {sn : ZFSet.{0}}
    (h : ZFSet.pair (ZFSet.pair (natZF i) (natZF k.1)) sn ∈ sockNameGraph n) :
    sn = sockName n i k := by
  obtain ⟨i', k', hEq⟩ := mem_sockNameGraph_iff.mp h; obtain ⟨h1, rfl⟩ := ZFSet.pair_injective hEq
  obtain ⟨ei, ek⟩ := ZFSet.pair_injective h1
  obtain rfl := natZF_injective ei; obtain rfl := Fin.ext (natZF_injective ek); rfl

private lemma pairNameGraph_uniq {n i : ℕ} {pn : ZFSet.{0}}
    (h : ZFSet.pair (natZF i) pn ∈ pairNameGraph n) : pn = pairName n i := by
  obtain ⟨i', hEq⟩ := mem_pairNameGraph_iff.mp h; obtain ⟨ei, rfl⟩ := ZFSet.pair_injective hEq
  obtain rfl := natZF_injective ei; rfl

private noncomputable def natIdxFn (f : ℕ → ZFSet.{0}) (x : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.iUnion fun t : {i : ℕ // x = natZF i} ↦ f t.1

private lemma natIdxFn_apply (f : ℕ → ZFSet.{0}) (i : ℕ) : natIdxFn f (natZF i) = f i := by
  ext w; simp only [natIdxFn, ZFSet.mem_iUnion]
  exact ⟨fun ⟨⟨_, h⟩, hw⟩ ↦ natZF_injective h ▸ hw, fun hw ↦ ⟨⟨i, rfl⟩, hw⟩⟩

private lemma iUnion_nat_mem {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (f : ℕ → ZFSet.{0})
    (hfM : ∀ i : ℕ, f i ∈ M₀) {P : M₀ → M₀ → Prop}
    (hDef : M₀.StDef 2 fun xs ↦ P (xs 0) (xs 1))
    (hEx : ∀ i : ℕ, P ⟨natZF i, hZF.isTransitiveClass.mem_of_mem
      hZF.isRudimentaryClosed.omega_mem (natZF_mem_omega i)⟩ ⟨f i, hfM i⟩)
    (hUniq : ∀ (i : ℕ) (z : M₀), P ⟨natZF i, hZF.isTransitiveClass.mem_of_mem
      hZF.isRudimentaryClosed.omega_mem (natZF_mem_omega i)⟩ z → z.1 = f i) :
    (ZFSet.iUnion fun i : ℕ ↦ {f i}) ∈ M₀ := by
  let F := natIdxFn f
  refine set_mem_of_stDef_uniq hZF hZF.isRudimentaryClosed.omega_mem hDef (f := F)
    (fun iM hiM ↦ ?_) (fun iM z hiM hP ↦ ?_) fun w ↦ by
      simp only [ZFSet.mem_iUnion, ZFSet.mem_singleton]
      exact ⟨fun ⟨i, h⟩ ↦ ⟨natZF i, natZF_mem_omega i, h.trans (natIdxFn_apply f i).symm⟩,
        fun ⟨_, hiM, h⟩ ↦ let ⟨i, hi⟩ := mem_omega_iff_exists_natZF.mp hiM
          ⟨i, h.trans (by dsimp only [F]; rw [hi, natIdxFn_apply])⟩⟩
  · obtain ⟨i, hi⟩ := mem_omega_iff_exists_natZF.mp hiM
    have hi' : iM = ⟨natZF i, hZF.isTransitiveClass.mem_of_mem
        hZF.isRudimentaryClosed.omega_mem (natZF_mem_omega i)⟩ := Subtype.ext hi
    exact ⟨⟨f i, hfM i⟩, hi' ▸ hEx i, by dsimp only [F]; rw [hi, natIdxFn_apply]⟩
  · obtain ⟨i, hi⟩ := mem_omega_iff_exists_natZF.mp hiM
    have hi' : iM = ⟨natZF i, hZF.isTransitiveClass.mem_of_mem
        hZF.isRudimentaryClosed.omega_mem (natZF_mem_omega i)⟩ := Subtype.ext hi
    exact (hUniq i z (hi' ▸ hP)).trans (by dsimp only [F]; rw [hi, natIdxFn_apply])

private lemma iUnion_fin_mem {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) {n : ℕ}
    (g : Fin n → ZFSet.{0}) (hgM : ∀ k : Fin n, g k ∈ M₀) :
    (ZFSet.iUnion fun k : Fin n ↦ {g k}) ∈ M₀ := by
  induction n with
  | zero =>
    convert hZF.isRudimentaryClosed.empty_mem using 1
    ext w; simp only [ZFSet.mem_iUnion, ZFSet.mem_singleton, ZFSet.notMem_empty, iff_false,
      not_exists]; exact fun k ↦ k.elim0
  | succ n ih =>
    have hEq : (ZFSet.iUnion fun k : Fin (n + 1) ↦ {g k}) =
        insert (g 0) (ZFSet.iUnion fun k : Fin n ↦ {g k.succ}) := by
      ext w; simp only [ZFSet.mem_insert_iff, ZFSet.mem_iUnion, ZFSet.mem_singleton]
      exact ⟨fun ⟨k, hk⟩ ↦ Fin.cases (motive := fun k ↦ w = g k → _)
          (fun h ↦ .inl h) (fun j h ↦ .inr ⟨j, h⟩) k hk,
        fun h ↦ h.elim (fun h ↦ ⟨0, h⟩) fun ⟨j, h⟩ ↦ ⟨j.succ, h⟩⟩
    rw [hEq]; exact hZF.isRudimentaryClosed.insert_mem (hgM 0) (ih _ fun k ↦ hgM k.succ)

private lemma checkOmegaGraph_mem {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) :
    checkOmegaGraph ∈ M₀ := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let oneM : M₀ := ⟨cohenSocksOne, cohenSocksOne_mem hZF⟩
  let P : M₀ → M₀ → Prop := fun m z ↦
    ∃ c : M₀, c.1 = ZFSet.checkName cohenSocksOne m.1 ∧ z.1 = ZFSet.pair m.1 c.1
  have hPDef : M₀.StDef 2 (fun xs ↦ P (xs 0) (xs 1)) := StDef.congr (fun xs ↦ by
      simp only [P, oneM, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <| StDef.ex ((((ZFClass.isDef_isCheckName hZF).fix
      oneM).relabel ![1, 0]).and ((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]))
  exact iUnion_nat_mem hZF (fun m ↦ ZFSet.pair (natZF m) (ZFSet.checkName cohenSocksOne (natZF m)))
    (fun m ↦ hrud.pair_mem (htr.mem_of_mem hrud.omega_mem (natZF_mem_omega m))
      (hZF.stChckNam_mem oneM.2 (htr.mem_of_mem hrud.omega_mem (natZF_mem_omega m))))
    hPDef (fun m ↦
      ⟨⟨_, hZF.stChckNam_mem oneM.2 (htr.mem_of_mem hrud.omega_mem (natZF_mem_omega m))⟩,
        rfl, rfl⟩)
    fun m _ ⟨_, h1, h2⟩ ↦ h2.trans (by rw [h1])

private lemma realNameGraph_mem {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n : ℕ) :
    realNameGraph n ∈ M₀ := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let cgM : M₀ := ⟨checkOmegaGraph, checkOmegaGraph_mem hZF⟩
  let v1M : M₀ := ⟨natZF 1, vOmega_subset_of_isZFModel hZF (natZF_mem_vOmega 1)⟩
  let oneM : M₀ := ⟨cohenSocksOne, cohenSocksOne_mem hZF⟩
  let P0 (u₃ m z : M₀) : Prop := ∃ chk p₀ p₁ s₁ : M₀, ZFSet.pair m.1 chk.1 ∈ checkOmegaGraph ∧
    p₀.1 = ZFSet.pair u₃.1 m.1 ∧ p₁.1 = ZFSet.pair p₀.1 (natZF 1) ∧ s₁.1 = {p₁.1} ∧
    z.1 = ZFSet.pair chk.1 s₁.1
  have hP0_iff (u₃ w : M₀) : (∃ m : M₀, P0 u₃ m w) ↔ w.1 ∈ realNameOfIdx3 u₃.1 := by
    rw [mem_realNameOfIdx3_iff]
    exact ⟨fun ⟨m, _, _, _, _, h0, h2, h3, h4, h5⟩ ↦ let ⟨k, hk⟩ := mem_checkOmegaGraph_iff.mp h0
        ⟨k, h5.trans
          (by rw [h4, h3, h2, (ZFSet.pair_injective hk).2, (ZFSet.pair_injective hk).1])⟩,
      fun ⟨k, hwEq⟩ ↦ by
        have hmM := htr.mem_of_mem hrud.omega_mem (natZF_mem_omega k)
        have hp₀ := hrud.pair_mem u₃.2 hmM; have hp₁ := hrud.pair_mem hp₀ v1M.2
        exact ⟨⟨_, hmM⟩, ⟨_, hZF.stChckNam_mem oneM.2 hmM⟩, ⟨_, hp₀⟩, ⟨_, hp₁⟩,
          ⟨_, hrud.singleton_mem hp₁⟩, mem_checkOmegaGraph_iff.mpr ⟨k, rfl⟩, rfl, rfl, rfl, hwEq⟩⟩
  have hrealMem (u₃ : M₀) : realNameOfIdx3 u₃.1 ∈ M₀ := by
    have hPDef : M₀.StDef 2 (fun xs ↦ P0 u₃ (xs 0) (xs 1)) := StDef.congr (fun xs ↦ by
        simp only [P0, cgM, v1M, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <| StDef.ex (StDef.ex (StDef.ex (StDef.ex (
        (ZFClass.stDef_pairMem_const htr cgM 4 3).and <| (((ZFClass.isDef_isPair htr).fix
          u₃).relabel ![4, 2]).and <| ((((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).fix
          v1M).relabel ![2, 1]).and <| ((ZFClass.isDef_isSingleton htr).relabel ![1, 0]).and
        ((ZFClass.isDef_isPair htr).relabel ![3, 0, 5])))))
    exact iUnion_nat_mem hZF (fun k ↦ ZFSet.pair (ZFSet.checkName cohenSocksOne (natZF k))
        {ZFSet.pair (ZFSet.pair u₃.1 (natZF k)) (natZF 1)})
      (fun k ↦ let hmM := htr.mem_of_mem hrud.omega_mem (natZF_mem_omega k)
        hrud.pair_mem (hZF.stChckNam_mem oneM.2 hmM)
          (hrud.singleton_mem (hrud.pair_mem (hrud.pair_mem u₃.2 hmM) v1M.2)))
      hPDef (fun k ↦ let hkM := htr.mem_of_mem hrud.omega_mem (natZF_mem_omega k)
        ⟨⟨_, hZF.stChckNam_mem oneM.2 hkM⟩, ⟨_, hrud.pair_mem u₃.2 hkM⟩,
          ⟨_, hrud.pair_mem (hrud.pair_mem u₃.2 hkM) v1M.2⟩,
          ⟨_, hrud.singleton_mem (hrud.pair_mem (hrud.pair_mem u₃.2 hkM) v1M.2)⟩,
          mem_checkOmegaGraph_iff.mpr ⟨k, rfl⟩, rfl, rfl, rfl, rfl⟩)
      fun k _ ⟨_, _, _, _, h0, h2, h3, h4, h5⟩ ↦
        h5.trans (by rw [h4, h3, h2, checkOmegaGraph_uniq h0])
  have hQDef : M₀.StDef 2 (fun xs ↦ ∃ m : M₀, P0 (xs 0) m (xs 1)) := StDef.congr (fun xs ↦ by
      simp only [P0, cgM, v1M, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <| StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (
      (ZFClass.stDef_pairMem_const htr cgM 4 3).and <| ((ZFClass.isDef_isPair htr).relabel
        ![5, 4, 2]).and <| ((((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).fix v1M).relabel
        ![2, 1]).and <| ((ZFClass.isDef_isSingleton htr).relabel ![1, 0]).and
      ((ZFClass.isDef_isPair htr).relabel ![3, 0, 6]))))))
  refine graph_mem_of_fiber hZF (idx3Space_mem_of_isZFModel hZF n)
    (fun x hx ↦ hrealMem ⟨x, htr.mem_of_mem (idx3Space_mem_of_isZFModel hZF n) hx⟩)
    hQDef (fun u₃ _ w ↦ hP0_iff u₃ w) fun w ↦ mem_realNameGraph_iff.trans ?_
  exact ⟨fun ⟨i, k, r, h⟩ ↦
      ⟨_, sockIdx3_mem_idx3Space i k r, h.trans (by rw [realName_eq_realNameOfIdx3])⟩,
    fun ⟨_, hx, h⟩ ↦ let ⟨i, k, r, hEq⟩ := mem_idx3Space_iff.mp hx
      ⟨i, k, r, h.trans (by rw [hEq, realName_eq_realNameOfIdx3])⟩⟩

private lemma fiberPair_mem_of_graph {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {X Y G target : ZFSet.{0}} (hX : X ∈ M₀) (hY : Y ∈ M₀) (hG : G ∈ M₀)
    (hGfun : ∀ x ∈ X, ∀ y ∈ Y, ∃ b, ZFSet.pair (ZFSet.pair x y) b ∈ G ∧
      ∀ b', ZFSet.pair (ZFSet.pair x y) b' ∈ G → b' = b)
    {F : ZFSet.{0} → ZFSet.{0}} (hF : ∀ x ∈ X, ∀ w, w ∈ F x ↔ ∃ y ∈ Y, ∃ b,
      ZFSet.pair (ZFSet.pair x y) b ∈ G ∧ w = ZFSet.pair b cohenSocksOne)
    (hTgt : ∀ w, w ∈ target ↔ ∃ x ∈ X, w = ZFSet.pair x (F x)) : target ∈ M₀ := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let GM : M₀ := ⟨G, hG⟩; let YM : M₀ := ⟨Y, hY⟩
  let oneM : M₀ := ⟨cohenSocksOne, cohenSocksOne_mem hZF⟩
  let P0 (x y w : M₀) : Prop := ∃ xy b : M₀, xy.1 = ZFSet.pair x.1 y.1 ∧
    ZFSet.pair xy.1 b.1 ∈ G ∧ w.1 = ZFSet.pair b.1 cohenSocksOne
  have hP0Def (x : M₀) : M₀.StDef 2 (fun xs ↦ P0 x (xs 0) (xs 1)) := StDef.congr (fun xs ↦ by
      simp only [P0, GM, oneM, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <| StDef.ex (StDef.ex ((((ZFClass.isDef_isPair htr).fix
      x).relabel ![2, 1]).and <| (ZFClass.stDef_pairMem_const htr GM 1 0).and
      ((((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).fix oneM).relabel ![0, 3])))
  have hFmem (x : ZFSet.{0}) (hx : x ∈ X) : F x ∈ M₀ := by
    have hxM := htr.mem_of_mem hX hx
    refine set_mem_of_stDef_map hZF hY (hP0Def ⟨x, hxM⟩) (fun y hy ↦ ?_)
      (fun y z hy ⟨_, b, h1, h2, h3⟩ ↦ (hF x hx z.1).mpr ⟨y.1, hy, b.1, h1 ▸ h2, h3⟩)
      fun w hw ↦ ?_
    · obtain ⟨b, hbG, hbU⟩ := hGfun x hx y.1 hy
      have hbM := pair_right_mem htr (htr.mem_of_mem hG hbG)
      exact ⟨⟨_, hrud.pair_mem hbM oneM.2⟩, ⟨⟨_, hrud.pair_mem hxM y.2⟩, ⟨_, hbM⟩, rfl, hbG, rfl⟩,
        fun z ⟨_, b', h1, h2, h3⟩ ↦ Subtype.ext (by dsimp only; rw [h3, hbU b'.1 (h1 ▸ h2)])⟩
    · obtain ⟨y, hy, b, hbG, rfl⟩ := (hF x hx w).mp hw
      obtain ⟨b₀, _, hb₀U⟩ := hGfun x hx y hy
      exact ⟨⟨_, htr.mem_of_mem hY hy⟩, hy, fun z ⟨_, b', h1, h2, h3⟩ ↦
        h3.trans (by rw [hb₀U b'.1 (h1 ▸ h2), hb₀U b hbG])⟩
  have hQDef : M₀.StDef 2 (fun xs ↦ ∃ y : M₀, y.1 ∈ Y ∧ P0 (xs 0) y (xs 1)) :=
    StDef.congr (fun xs ↦ by simp only [P0, GM, YM, oneM, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex ((StDef.of_mem_const 0 YM).and <| StDef.ex (StDef.ex
        (((ZFClass.isDef_isPair htr).relabel ![3, 2, 1]).and <|
          (ZFClass.stDef_pairMem_const htr GM 1 0).and
          ((((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).fix oneM).relabel ![0, 4]))))
  refine graph_mem_of_fiber hZF hX hFmem (Q := fun x w ↦ ∃ y : M₀, y.1 ∈ Y ∧ P0 x y w) hQDef
    (fun x hx w ↦ ?_) hTgt
  rw [hF x.1 hx]; exact ⟨fun ⟨y, hy, _, b, h1, h2, h3⟩ ↦ ⟨y.1, hy, b.1, h1 ▸ h2, h3⟩,
    fun ⟨y, hy, b, hbG, hwEq⟩ ↦ let hyM := htr.mem_of_mem hY hy
      ⟨⟨_, hyM⟩, hy, ⟨_, hrud.pair_mem x.2 hyM⟩, ⟨_, pair_right_mem htr (htr.mem_of_mem hG hbG)⟩,
        rfl, hbG, hwEq⟩⟩

private lemma sockNameGraph_mem {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n : ℕ) :
    sockNameGraph n ∈ M₀ := by
  let hrud := hZF.isRudimentaryClosed
  let domM := hrud.prod_mem hrud.omega_mem (vOmega_subset_of_isZFModel hZF (natZF_mem_vOmega n))
  let F : ZFSet.{0} → ZFSet.{0} := fun ik ↦ ZFSet.iUnion
    fun t : {p : ℕ × Fin n // ik = ZFSet.pair (natZF p.1) (natZF p.2.1)} ↦ sockName n t.1.1 t.1.2
  have hF_eq (i : ℕ) (k : Fin n) : F (ZFSet.pair (natZF i) (natZF k.1)) = sockName n i k := by
    ext w; simp only [F, ZFSet.mem_iUnion]
    exact ⟨fun ⟨⟨_, h⟩, hw⟩ ↦ let ⟨ei, ek⟩ := ZFSet.pair_injective h
        natZF_injective ei ▸ Fin.ext (natZF_injective ek) ▸ hw, fun hw ↦ ⟨⟨(i, k), rfl⟩, hw⟩⟩
  have decProd (x : ZFSet.{0}) (hx : x ∈ ZFSet.prod ZFSet.omega.{0} (natZF n)) :
      ∃ (i : ℕ) (k : Fin n), x = ZFSet.pair (natZF i) (natZF k.1) := by
    obtain ⟨_, hi, _, hk, hEq⟩ := ZFSet.mem_prod.mp hx
    obtain ⟨i, hi'⟩ := mem_omega_iff_exists_natZF.mp hi
    obtain ⟨k, hk'⟩ := mem_natZF_iff_exists_fin.mp hk; exact ⟨i, k, by rw [hEq, hi', hk']⟩
  have decG {i r : ℕ} {k : Fin n} {b : ZFSet.{0}} (hb : ZFSet.pair (ZFSet.pair (ZFSet.pair
      (natZF i) (natZF k.1)) (natZF r)) b ∈ realNameGraph n) : b = realName n i k r := by
    obtain ⟨i', k', r', hEq'⟩ := mem_realNameGraph_iff.mp hb
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq'
    obtain ⟨rfl, rfl, rfl⟩ := sockIdx3_injective (h1.symm.trans (sockIdx3_def i k r).symm); exact h2
  refine fiberPair_mem_of_graph hZF domM hrud.omega_mem (realNameGraph_mem hZF n)
    (target := sockNameGraph n) (F := F) (fun x hx y hy ↦ ?_) (fun x hx w ↦ ?_) (fun w ↦ ?_)
  · obtain ⟨i, k, hEq⟩ := decProd x hx; obtain ⟨r, hr'⟩ := mem_omega_iff_exists_natZF.mp hy
    exact ⟨realName n i k r, mem_realNameGraph_iff.mpr
      ⟨i, k, r, by rw [hEq, hr', sockIdx3_def]⟩, fun b' hb' ↦ decG (by rwa [← hEq, ← hr'])⟩
  · obtain ⟨i, k, hEq⟩ := decProd x hx; rw [hEq, hF_eq, mem_sockName_iff]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨natZF r, natZF_mem_omega r, realName n i k r,
        mem_realNameGraph_iff.mpr ⟨i, k, r, by rw [sockIdx3_def]⟩, hr⟩,
      fun ⟨_, hy, b, hbG, hw⟩ ↦ let ⟨r, hr'⟩ := mem_omega_iff_exists_natZF.mp hy
        ⟨r, hw.trans (congrArg (ZFSet.pair · cohenSocksOne) (decG (by rwa [← hr'])))⟩⟩
  · rw [mem_sockNameGraph_iff]
    exact ⟨fun ⟨i, k, h⟩ ↦
        ⟨_, ZFSet.pair_mem_prod.mpr ⟨natZF_mem_omega i, natZF_mem_iff.mpr k.2⟩,
          h.trans (by rw [hF_eq])⟩,
      fun ⟨_, hik, h⟩ ↦ let ⟨i, k, hEq⟩ := decProd _ hik; ⟨i, k, h.trans (by rw [hEq, hF_eq])⟩⟩

private lemma pairNameGraph_mem {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n : ℕ) :
    pairNameGraph n ∈ M₀ := by
  let F := natIdxFn (pairName n)
  have hF_eq (i : ℕ) : F (natZF i) = pairName n i := natIdxFn_apply _ i
  refine fiberPair_mem_of_graph hZF hZF.isRudimentaryClosed.omega_mem
    (vOmega_subset_of_isZFModel hZF (natZF_mem_vOmega n)) (sockNameGraph_mem hZF n)
    (target := pairNameGraph n) (F := F) (fun x hx y hy ↦ ?_) (fun x hx w ↦ ?_) (fun w ↦ ?_)
  · obtain ⟨i, hi⟩ := mem_omega_iff_exists_natZF.mp hx
    obtain ⟨k, hk⟩ := mem_natZF_iff_exists_fin.mp hy
    exact ⟨sockName n i k, mem_sockNameGraph_iff.mpr ⟨i, k, by rw [hi, hk]⟩,
      fun _ hb' ↦ by rw [hi, hk] at hb'; exact sockNameGraph_uniq hb'⟩
  · obtain ⟨i, hi⟩ := mem_omega_iff_exists_natZF.mp hx; rw [hi]
    refine (hF_eq i ▸ mem_pairName_iff).trans ⟨fun ⟨k, hk⟩ ↦ ⟨natZF k.1, natZF_mem_iff.mpr k.2,
        sockName n i k, mem_sockNameGraph_iff.mpr ⟨i, k, rfl⟩, hk⟩,
      fun ⟨_, hy, _, hbG, hw⟩ ↦ let ⟨k, hk⟩ := mem_natZF_iff_exists_fin.mp hy
        ⟨k, hw.trans (by rw [hk] at hbG; rw [sockNameGraph_uniq hbG])⟩⟩
  · rw [mem_pairNameGraph_iff]
    exact ⟨fun ⟨i, h⟩ ↦ ⟨_, natZF_mem_omega i, h.trans (by rw [hF_eq])⟩,
      fun ⟨_, hiM, h⟩ ↦ let ⟨i, hi⟩ := mem_omega_iff_exists_natZF.mp hiM
        ⟨i, h.trans (by rw [hi, hF_eq])⟩⟩

private lemma pair_right_mem_of_graph {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G x y : ZFSet.{0}} (hG : G ∈ M₀) (hxy : ZFSet.pair x y ∈ G) : y ∈ M₀ :=
  pair_right_mem hZF.isTransitiveClass (hZF.isTransitiveClass.mem_of_mem hG hxy)

theorem realName_mem {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n i : ℕ) (k : Fin n) (r : ℕ) :
    realName n i k r ∈ M₀ :=
  pair_right_mem_of_graph hZF (realNameGraph_mem hZF n) (mem_realNameGraph_iff.mpr ⟨i, k, r, rfl⟩)

theorem sockName_mem {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n i : ℕ) (k : Fin n) :
    sockName n i k ∈ M₀ :=
  pair_right_mem_of_graph hZF (sockNameGraph_mem hZF n) (mem_sockNameGraph_iff.mpr ⟨i, k, rfl⟩)

theorem pairName_mem {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n i : ℕ) : pairName n i ∈ M₀ :=
  pair_right_mem_of_graph hZF (pairNameGraph_mem hZF n) (mem_pairNameGraph_iff.mpr ⟨i, rfl⟩)

theorem bundleName_mem {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n : ℕ) : bundleName n ∈ M₀ := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let cgM : M₀ := ⟨checkOmegaGraph, checkOmegaGraph_mem hZF⟩
  let pgM : M₀ := ⟨pairNameGraph n, pairNameGraph_mem hZF n⟩
  let oneM : M₀ := ⟨cohenSocksOne, cohenSocksOne_mem hZF⟩
  let P : M₀ → M₀ → Prop := fun iM z ↦ ∃ chk pn sp : M₀, ZFSet.pair iM.1 chk.1 ∈ checkOmegaGraph ∧
    ZFSet.pair iM.1 pn.1 ∈ pairNameGraph n ∧ sp.1 = ZFSet.stPairNm cohenSocksOne chk.1 pn.1 ∧
    z.1 = ZFSet.pair sp.1 cohenSocksOne
  have hPDef : M₀.StDef 2 (fun xs ↦ P (xs 0) (xs 1)) := StDef.congr (fun xs ↦ by
      simp only [P, cgM, pgM, oneM, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <| StDef.ex (StDef.ex (StDef.ex (
      (ZFClass.stDef_pairMem_const htr cgM 3 2).and <| (ZFClass.stDef_pairMem_const htr pgM 3 1).and
      <| ((isDef_stPairNm_fixed hZF oneM).relabel ![2, 1, 0]).and
      ((((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).fix oneM).relabel ![0, 4]))))
  exact iUnion_nat_mem hZF (fun i ↦ ZFSet.pair (ZFSet.stPairNm cohenSocksOne
      (ZFSet.checkName cohenSocksOne (natZF i)) (pairName n i)) cohenSocksOne)
    (fun i ↦ hrud.pair_mem (stPairNm_mem hrud oneM.2 (hZF.stChckNam_mem oneM.2
      (htr.mem_of_mem hrud.omega_mem (natZF_mem_omega i))) (pairName_mem hZF n i)) oneM.2)
    hPDef (fun i ↦ let hiM := htr.mem_of_mem hrud.omega_mem (natZF_mem_omega i)
      ⟨⟨_, hZF.stChckNam_mem oneM.2 hiM⟩, ⟨_, pairName_mem hZF n i⟩,
        ⟨_, stPairNm_mem hrud oneM.2 (hZF.stChckNam_mem oneM.2 hiM) (pairName_mem hZF n i)⟩,
        mem_checkOmegaGraph_iff.mpr ⟨i, rfl⟩, mem_pairNameGraph_iff.mpr ⟨i, rfl⟩, rfl, rfl⟩)
    fun i _ ⟨_, _, _, h1, h2, h3, h4⟩ ↦
      h4.trans (by rw [h3, checkOmegaGraph_uniq h1, pairNameGraph_uniq h2])

theorem unionName_mem {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n : ℕ) : unionName n ∈ M₀ := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let sgM : M₀ := ⟨sockNameGraph n, sockNameGraph_mem hZF n⟩
  let oneM : M₀ := ⟨cohenSocksOne, cohenSocksOne_mem hZF⟩
  let domM := hrud.prod_mem hrud.omega_mem (vOmega_subset_of_isZFModel hZF (natZF_mem_vOmega n))
  let P : M₀ → M₀ → Prop := fun ik z ↦
    ∃ sn : M₀, ZFSet.pair ik.1 sn.1 ∈ sockNameGraph n ∧ z.1 = ZFSet.pair sn.1 cohenSocksOne
  have hPDef : M₀.StDef 2 (fun xs ↦ P (xs 0) (xs 1)) := StDef.congr (fun xs ↦ by
      simp only [P, sgM, oneM, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <| StDef.ex ((ZFClass.stDef_pairMem_const htr sgM 1 0).and
      ((((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).fix oneM).relabel ![0, 2]))
  let F : ZFSet.{0} → ZFSet.{0} := fun ik ↦ ZFSet.iUnion
    fun t : {p : ℕ × Fin n // ik = ZFSet.pair (natZF p.1) (natZF p.2.1)} ↦
      ZFSet.pair (sockName n t.1.1 t.1.2) cohenSocksOne
  have hF (i : ℕ) (k : Fin n) :
      F (ZFSet.pair (natZF i) (natZF k.1)) = ZFSet.pair (sockName n i k) cohenSocksOne := by
    ext w; simp only [F, ZFSet.mem_iUnion]
    exact ⟨fun ⟨⟨_, h⟩, hw⟩ ↦ let ⟨ei, ek⟩ := ZFSet.pair_injective h
        natZF_injective ei ▸ Fin.ext (natZF_injective ek) ▸ hw, fun hw ↦ ⟨⟨(i, k), rfl⟩, hw⟩⟩
  refine set_mem_of_stDef_uniq hZF domM hPDef (f := F) (fun ik hik ↦ ?_)
    (fun ik z _ ⟨_, h1, h2⟩ ↦ ?_) fun w ↦ mem_unionName_iff.trans
      ⟨fun ⟨i, k, h⟩ ↦ ⟨_, ZFSet.pair_mem_prod.mpr ⟨natZF_mem_omega i, natZF_mem_iff.mpr k.2⟩,
          h.trans (by rw [hF])⟩,
       fun ⟨ik, hik, h⟩ ↦ by
          obtain ⟨_, hi, _, hk, hikEq⟩ := ZFSet.mem_prod.mp hik
          obtain ⟨i, hi'⟩ := mem_omega_iff_exists_natZF.mp hi
          obtain ⟨k, hk'⟩ := mem_natZF_iff_exists_fin.mp hk
          exact ⟨i, k, h.trans (by rw [hikEq, hi', hk', hF])⟩⟩
  · obtain ⟨_, hi, _, hk, hikEq⟩ := ZFSet.mem_prod.mp hik
    obtain ⟨i, hi'⟩ := mem_omega_iff_exists_natZF.mp hi
    obtain ⟨k, hk'⟩ := mem_natZF_iff_exists_fin.mp hk; have hsn := sockName_mem hZF n i k
    exact ⟨⟨_, hrud.pair_mem hsn oneM.2⟩, ⟨⟨_, hsn⟩,
      mem_sockNameGraph_iff.mpr ⟨i, k, by dsimp only; rw [hikEq, hi', hk']⟩, rfl⟩,
      by dsimp only [oneM]; rw [hikEq, hi', hk', hF]⟩
  · obtain ⟨i', k', hEq⟩ := mem_sockNameGraph_iff.mp h1
    obtain ⟨hik', hsnEq⟩ := ZFSet.pair_injective hEq
    exact h2.trans (by rw [hsnEq, hik', hF])

theorem fiberEnumName_mem {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n i : ℕ) :
    fiberEnumName n i ∈ M₀ :=
  let hrud := hZF.isRudimentaryClosed; let hone := cohenSocksOne_mem hZF
  iUnion_fin_mem hZF _ fun k ↦ hrud.pair_mem (stPairNm_mem hrud hone (hZF.stChckNam_mem hone
    (vOmega_subset_of_isZFModel hZF (natZF_mem_vOmega k.1))) (sockName_mem hZF n i k)) hone

/-! ### 2. Symmetry and Hereditarily Symmetric Names -/

private lemma singleton_pair_mem_cohenSocksPoset {n i : ℕ} {k : Fin n} {r m : ℕ} {v : ZFSet.{0}}
    (hv : v ∈ natZF 2) : {ZFSet.pair (sockIdx4 i k r m) v} ∈ cohenSocksPoset n := by
  simpa only [cohenSocksOne_def, insert_empty_eq] using
    (insert_mem_cohenSocksPoset (n := n) (i := i) (k := k) (r := r) (m := m)
      (isZFForcingPoset_cohenSocks n).1 hv
      (fun _ h ↦ by rw [cohenSocksOne_def] at h; exact ZFSet.notMem_empty _ h)).1

private lemma actCond_singleton_pair {n i : ℕ} {k : Fin n} {r m : ℕ} {v : ZFSet.{0}}
    (hv : v ∈ natZF 2) (g : GPerm n) : actCond n g {ZFSet.pair (sockIdx4 i k r m) v} =
      {ZFSet.pair (sockIdx4 i (g.ρ i k) (g.σ i r) m) v} := by
  have hgp := actCond_mem_poset g (singleton_pair_mem_cohenSocksPoset (i := i) (k := k)
    (r := r) (m := m) hv)
  ext z; rw [ZFSet.mem_singleton]; exact ⟨fun hz ↦ by
      obtain ⟨u, v', rfl⟩ := (mem_cohenSocksPoset_iff.mp hgp).2.2.1 z hz
      obtain ⟨u', hu', rfl⟩ := pair_mem_actCond_iff.mp hz
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hu'); rw [actIdx4_sockIdx4],
    fun h ↦ h ▸ pair_mem_actCond_iff.mpr ⟨_, ZFSet.mem_singleton.mpr rfl, actIdx4_sockIdx4 ..⟩⟩

private lemma actName_eq_of_bij {n : ℕ} {g : GPerm n} {ι : Type} (e : ι ≃ ι)
    {σ₁ p₁ σ₂ p₂ : ι → ZFSet.{0}} {A B : ZFSet.{0}}
    (hA : ∀ z, z ∈ A ↔ ∃ i, z = ZFSet.pair (σ₁ i) (p₁ i))
    (hB : ∀ z, z ∈ B ↔ ∃ i, z = ZFSet.pair (σ₂ i) (p₂ i)) (hp₁ : ∀ i, p₁ i ∈ cohenSocksPoset n)
    (hact : ∀ i, actName n g (σ₁ i) = σ₂ (e i) ∧ actCond n g (p₁ i) = p₂ (e i)) :
    actName n g A = B := by
  ext z; rw [mem_actName_iff, hB]; constructor
  · rintro (⟨σ, p, hmem, _, rfl⟩ | ⟨hmem, hnot⟩)
    · obtain ⟨i, hEq⟩ := (hA _).mp hmem; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨e i, by rw [(hact i).1, (hact i).2]⟩
    · obtain ⟨i, rfl⟩ := (hA _).mp hmem; exact (hnot ⟨_, _, rfl, hp₁ i⟩).elim
  · rintro ⟨j, rfl⟩; exact .inl ⟨σ₁ (e.symm j), p₁ (e.symm j), (hA _).mpr ⟨_, rfl⟩, hp₁ _,
      by rw [(hact (e.symm j)).1, (hact (e.symm j)).2, Equiv.apply_symm_apply]⟩

private lemma isHS_of_empty_supp {n : ℕ} {A : ZFSet.{0}}
    (hmem : ∀ z ∈ A, ∃ σ p, z = ZFSet.pair σ p ∧ p ∈ cohenSocksPoset n ∧ IsHS n σ)
    (hact : ∀ g : GPerm n, actName n g A = A) : IsHS n A :=
  isHS_iff.mpr ⟨hmem, hasFiniteSupport_iff.mpr ⟨∅, isSym_iff.mpr fun g _ ↦ hact g⟩⟩

theorem actName_realName {n i : ℕ} {k : Fin n} {r : ℕ} (g : GPerm n) :
    actName n g (realName n i k r) = realName n i (g.ρ i k) (g.σ i r) :=
  have hv1 : natZF 1 ∈ natZF 2 := natZF_mem_iff.mpr (by omega)
  actName_eq_of_bij (Equiv.refl ℕ) (fun _ ↦ mem_realName_iff) (fun _ ↦ mem_realName_iff)
    (fun _ ↦ singleton_pair_mem_cohenSocksPoset hv1)
    (fun _ ↦ ⟨actName_checkName n g _, actCond_singleton_pair hv1 g⟩)

theorem isHS_realName (n i : ℕ) (k : Fin n) (r : ℕ) : IsHS n (realName n i k r) :=
  have hv1 : natZF 1 ∈ natZF 2 := natZF_mem_iff.mpr (by omega)
  isHS_iff.mpr ⟨fun _ hz ↦ let ⟨m, hm⟩ := mem_realName_iff.mp hz
      ⟨_, _, hm, singleton_pair_mem_cohenSocksPoset hv1, isHS_checkName n (natZF m)⟩,
    hasFiniteSupport_iff.mpr ⟨{(i, k, r)}, isSym_iff.mpr fun g hg ↦
      let ⟨hρ, hσ⟩ := (mem_fixSubgroup_iff.mp hg) (i, k, r) (Finset.mem_singleton_self _)
      by rw [actName_realName, hρ, hσ]⟩⟩

theorem actName_sockName {n i : ℕ} {k : Fin n} (g : GPerm n) :
    actName n g (sockName n i k) = sockName n i (g.ρ i k) :=
  actName_eq_of_bij (g.σ i) (fun _ ↦ mem_sockName_iff) (fun _ ↦ mem_sockName_iff)
    (fun _ ↦ (isZFForcingPoset_cohenSocks n).1)
    (fun _ ↦ ⟨actName_realName g, by rw [cohenSocksOne_def, actCond_empty]⟩)

theorem isHS_sockName (n i : ℕ) (k : Fin n) : IsHS n (sockName n i k) :=
  isHS_iff.mpr ⟨fun _ hz ↦ let ⟨r, h⟩ := mem_sockName_iff.mp hz
      ⟨_, _, h, (isZFForcingPoset_cohenSocks n).1, isHS_realName n i k r⟩,
    hasFiniteSupport_iff.mpr ⟨{(i, k, 0)}, isSym_iff.mpr fun g hg ↦ by
      rw [actName_sockName,
        ((mem_fixSubgroup_iff.mp hg) (i, k, 0) (Finset.mem_singleton_self _)).1]⟩⟩

theorem actName_pairName {n i : ℕ} (g : GPerm n) : actName n g (pairName n i) = pairName n i :=
  actName_eq_of_bij (g.ρ i) (fun _ ↦ mem_pairName_iff) (fun _ ↦ mem_pairName_iff)
    (fun _ ↦ (isZFForcingPoset_cohenSocks n).1)
    (fun _ ↦ ⟨actName_sockName g, by rw [cohenSocksOne_def, actCond_empty]⟩)

theorem isHS_pairName (n i : ℕ) : IsHS n (pairName n i) :=
  isHS_of_empty_supp (fun _ hz ↦ let ⟨k, h⟩ := mem_pairName_iff.mp hz
    ⟨_, _, h, (isZFForcingPoset_cohenSocks n).1, isHS_sockName n i k⟩) actName_pairName

theorem actName_bundleName {n : ℕ} (g : GPerm n) : actName n g (bundleName n) = bundleName n :=
  actName_eq_of_bij (Equiv.refl ℕ) (fun _ ↦ mem_bundleName_iff) (fun _ ↦ mem_bundleName_iff)
    (fun _ ↦ (isZFForcingPoset_cohenSocks n).1)
    (fun _ ↦ ⟨by rw [actName_stPairNm, actName_checkName, actName_pairName]; rfl,
      by rw [cohenSocksOne_def, actCond_empty]⟩)

theorem isHS_bundleName (n : ℕ) : IsHS n (bundleName n) :=
  isHS_of_empty_supp (fun _ hz ↦ let ⟨i, h⟩ := mem_bundleName_iff.mp hz
    ⟨_, _, h, (isZFForcingPoset_cohenSocks n).1,
      isHS_stPairNm (isHS_checkName n (natZF i)) (isHS_pairName n i)⟩) actName_bundleName

theorem actName_unionName {n : ℕ} (g : GPerm n) : actName n g (unionName n) = unionName n :=
  actName_eq_of_bij ⟨fun t ↦ (t.1, g.ρ t.1 t.2), fun t ↦ (t.1, (g.ρ t.1).symm t.2),
      fun t ↦ Prod.ext rfl ((g.ρ t.1).symm_apply_apply t.2),
      fun t ↦ Prod.ext rfl ((g.ρ t.1).apply_symm_apply t.2)⟩
    (fun _ ↦ mem_unionName_iff.trans ⟨fun ⟨i, k, h⟩ ↦ ⟨(i, k), h⟩, fun ⟨t, h⟩ ↦ ⟨t.1, t.2, h⟩⟩)
    (fun _ ↦ mem_unionName_iff.trans ⟨fun ⟨i, k, h⟩ ↦ ⟨(i, k), h⟩, fun ⟨t, h⟩ ↦ ⟨t.1, t.2, h⟩⟩)
    (fun _ ↦ (isZFForcingPoset_cohenSocks n).1)
    (fun _ ↦ ⟨actName_sockName g, by rw [cohenSocksOne_def, actCond_empty]⟩)

theorem isHS_unionName (n : ℕ) : IsHS n (unionName n) :=
  isHS_of_empty_supp (fun _ hz ↦ let ⟨i, k, h⟩ := mem_unionName_iff.mp hz
    ⟨_, _, h, (isZFForcingPoset_cohenSocks n).1, isHS_sockName n i k⟩) actName_unionName

theorem isHS_fiberEnumName (n i : ℕ) : IsHS n (fiberEnumName n i) :=
  isHS_iff.mpr ⟨fun _ hz ↦ let ⟨k, h⟩ := mem_fiberEnumName_iff.mp hz
      ⟨_, _, h, (isZFForcingPoset_cohenSocks n).1,
        isHS_stPairNm (isHS_checkName n (natZF k.1)) (isHS_sockName n i k)⟩,
    hasFiniteSupport_iff.mpr ⟨Finset.univ.image fun k : Fin n ↦ (i, k, 0), isSym_iff.mpr fun g hg ↦
      actName_eq_of_bij (Equiv.refl (Fin n)) (fun _ ↦ mem_fiberEnumName_iff)
        (fun _ ↦ mem_fiberEnumName_iff) (fun _ ↦ (isZFForcingPoset_cohenSocks n).1) fun k ↦
        ⟨by
          have hk := (mem_fixSubgroup_iff.mp hg) (i, k, 0)
            (Finset.mem_image_of_mem _ (Finset.mem_univ k))
          rw [actName_stPairNm, actName_checkName, actName_sockName, hk.1]; rfl,
         by rw [cohenSocksOne_def, actCond_empty]⟩⟩⟩

/-! ### 3. Generic Evaluations, Distinctness, and Weak Divisibility -/

private lemma mem_nameVal_one_iff {n : ℕ} {M₀ : ZFClass.{0}} {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G)
    {ι : Type} {f : ι → ZFSet.{0}} {nm z : ZFSet.{0}}
    (hnm : ∀ w, w ∈ nm ↔ ∃ i : ι, w = ZFSet.pair (f i) cohenSocksOne) :
    z ∈ ZFSet.nameVal G nm ↔ ∃ i : ι, z = ZFSet.nameVal G (f i) := by
  rw [ZFSet.mem_nameVal_iff]
  exact ⟨fun ⟨_, _, _, hm, h⟩ ↦ let ⟨i, hEq⟩ := (hnm _).mp hm
      ⟨i, h ▸ (ZFSet.pair_injective hEq).1 ▸ rfl⟩,
    fun ⟨i, h⟩ ↦ ⟨_, _, hG.2.1, (hnm _).mpr ⟨i, rfl⟩, h.symm⟩⟩

private lemma mem_nameVal_sockName_iff {n i : ℕ} {k : Fin n} {M₀ : ZFClass.{0}} {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) {z : ZFSet.{0}} :
    z ∈ ZFSet.nameVal G (sockName n i k) ↔ ∃ r : ℕ, z = ZFSet.nameVal G (realName n i k r) :=
  mem_nameVal_one_iff hG fun _ ↦ mem_sockName_iff

private lemma mem_nameVal_pairName_iff {n i : ℕ} {M₀ : ZFClass.{0}} {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) {z : ZFSet.{0}} :
    z ∈ ZFSet.nameVal G (pairName n i) ↔ ∃ k : Fin n, z = ZFSet.nameVal G (sockName n i k) :=
  mem_nameVal_one_iff hG fun _ ↦ mem_pairName_iff

private lemma mem_nameVal_bundleName_iff {n : ℕ} {M₀ : ZFClass.{0}} {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) {z : ZFSet.{0}} :
    z ∈ ZFSet.nameVal G (bundleName n) ↔
      ∃ i : ℕ, z = ZFSet.pair (natZF i) (ZFSet.nameVal G (pairName n i)) :=
  (mem_nameVal_one_iff hG fun _ ↦ mem_bundleName_iff).trans (exists_congr fun _ ↦ by
    rw [ZFSet.stNmVal_pairName hG.2.1, ZFSet.nameVal_checkName hG.2.1])

private lemma mem_nameVal_unionName_iff {n : ℕ} {M₀ : ZFClass.{0}} {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) {z : ZFSet.{0}} :
    z ∈ ZFSet.nameVal G (unionName n) ↔
      ∃ (i : ℕ) (k : Fin n), z = ZFSet.nameVal G (sockName n i k) :=
  (mem_nameVal_one_iff hG (f := fun t : ℕ × Fin n ↦ sockName n t.1 t.2) fun _ ↦
    mem_unionName_iff.trans ⟨fun ⟨i, k, h⟩ ↦ ⟨(i, k), h⟩, fun ⟨t, h⟩ ↦ ⟨t.1, t.2, h⟩⟩).trans
    ⟨fun ⟨t, h⟩ ↦ ⟨t.1, t.2, h⟩, fun ⟨i, k, h⟩ ↦ ⟨(i, k), h⟩⟩

private lemma mem_nameVal_fiberEnumName_iff {n i : ℕ} {M₀ : ZFClass.{0}} {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) {z : ZFSet.{0}} :
    z ∈ ZFSet.nameVal G (fiberEnumName n i) ↔
      ∃ k : Fin n, z = ZFSet.pair (natZF k.1) (ZFSet.nameVal G (sockName n i k)) :=
  (mem_nameVal_one_iff hG fun _ ↦ mem_fiberEnumName_iff).trans (exists_congr fun _ ↦ by
    rw [ZFSet.stNmVal_pairName hG.2.1, ZFSet.nameVal_checkName hG.2.1])

private lemma exists_m_bound_of_mem_cohenSocksPoset {n : ℕ} {p : ZFSet.{0}}
    (hp : p ∈ cohenSocksPoset n) : ∃ M : ℕ, ∀ (i : ℕ) (k : Fin n) (r m : ℕ) (v : ZFSet.{0}),
      ZFSet.pair (sockIdx4 i k r m) v ∈ p → m < M := by
  classical
  have hfin := finite_of_mem_vOmega (mem_cohenSocksPoset_iff.mp hp).1
  let bnd : ZFSet.{0} → ℕ := fun z ↦ if h : ∃ t : ℕ × Fin n × ℕ × ℕ × ZFSet.{0},
      z = ZFSet.pair (sockIdx4 t.1 t.2.1 t.2.2.1 t.2.2.2.1) t.2.2.2.2 then
    h.choose.2.2.2.1 + 1 else 0
  refine ⟨hfin.toFinset.sup bnd, fun i k r m v hmem ↦ ?_⟩
  have hle := Finset.le_sup (f := bnd) (hfin.mem_toFinset.mpr hmem)
  have hbnd : bnd (ZFSet.pair (sockIdx4 i k r m) v) = m + 1 := by
    dsimp only [bnd]; split_ifs with h
    · obtain ⟨_, _, _, hm⟩ := sockIdx4_injective (ZFSet.pair_injective h.choose_spec).1; rw [← hm]
    · exact (h ⟨(i, k, r, m, v), rfl⟩).elim
  omega

/-- Distinct triples `(i, k, r)` evaluate to distinct Cohen reals in every generic extension. -/
theorem realName_val_ne {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G)
    {i₁ i₂ : ℕ} {k₁ k₂ : Fin n} {r₁ r₂ : ℕ} (hne : (i₁, k₁, r₁) ≠ (i₂, k₂, r₂)) :
    ZFSet.nameVal G (realName n i₁ k₁ r₁) ≠ ZFSet.nameVal G (realName n i₂ k₂ r₂) := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hP := isZFForcingPoset_cohenSocks n
  have hpM := cohenSocksPoset_mem hZF n; have hleM := cohenSocksLe_mem hZF n
  have hv1 : natZF 1 ∈ natZF 2 := natZF_mem_iff.mpr (by omega)
  have hv0 : natZF 0 ∈ natZF 2 := natZF_mem_iff.mpr (by omega)
  let u₁M : M₀ := ⟨sockIdx3 i₁ k₁ r₁, sockIdx3_mem_of_isZFModel hZF i₁ k₁ r₁⟩
  let u₂M : M₀ := ⟨sockIdx3 i₂ k₂ r₂, sockIdx3_mem_of_isZFModel hZF i₂ k₂ r₂⟩
  let v1M : M₀ := ⟨natZF 1, vOmega_subset_of_isZFModel hZF (natZF_mem_vOmega 1)⟩
  let v0M : M₀ := ⟨natZF 0, vOmega_subset_of_isZFModel hZF (natZF_mem_vOmega 0)⟩
  let ωM : M₀ := ⟨ZFSet.omega.{0}, hrud.omega_mem⟩
  let Q : ZFSet.{0} → Prop := fun p ↦ ∃ m : ℕ,
    ZFSet.pair (sockIdx4 i₁ k₁ r₁ m) (natZF 1) ∈ p ∧ ZFSet.pair (sockIdx4 i₂ k₂ r₂ m) (natZF 0) ∈ p
  have hQDef : M₀.StDef 1 (fun xs ↦ Q (xs 0).1) := StDef.congr (fun xs ↦ by
      simp only [Q, u₁M, u₂M, v1M, v0M, ωM, sockIdx4_def, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨m, h1, h2⟩ ↦ let hmM := htr.mem_of_mem ωM.2 (natZF_mem_omega m)
          ⟨⟨_, hmM⟩, ⟨_, hrud.pair_mem u₁M.2 hmM⟩, ⟨_, hrud.pair_mem u₂M.2 hmM⟩,
            natZF_mem_omega m, rfl, rfl, h1, h2⟩,
        fun ⟨_, _, _, hm, h1, h2, h3, h4⟩ ↦ let ⟨k, hk⟩ := mem_omega_iff_exists_natZF.mp hm
          ⟨k, by rw [← hk, ← h1]; exact h3, by rw [← hk, ← h2]; exact h4⟩⟩) <|
    StDef.ex (StDef.ex (StDef.ex ((StDef.of_mem_const 2 ωM).and
      <| (((ZFClass.isDef_isPair htr).fix u₁M).relabel ![2, 1]).and <|
      (((ZFClass.isDef_isPair htr).fix u₂M).relabel ![2, 0]).and <|
      ((((ZFClass.isDef_pairMem htr).relabel ![1, 0, 2]).fix v1M).relabel ![1, 3]).and
      ((((ZFClass.isDef_pairMem htr).relabel ![1, 0, 2]).fix v0M).relabel ![0, 3]))))
  let D := (cohenSocksPoset n).sep Q
  have hDM : D ∈ M₀ := hQDef.sep_mem htr hZF.satisfiesComprehension hpM
  have hDdense : ∀ p ∈ cohenSocksPoset n, ZFSet.pair p cohenSocksOne ∈ cohenSocksLe n →
      ∃ d ∈ D, ZFSet.pair d p ∈ cohenSocksLe n := by
    intro p hp _; obtain ⟨M, hM⟩ := exists_m_bound_of_mem_cohenSocksPoset hp
    let d₁ := insert (ZFSet.pair (sockIdx4 i₁ k₁ r₁ M) (natZF 1)) p
    have hd₁p := insert_mem_cohenSocksPoset (n := n) (i := i₁) (k := k₁) (r := r₁)
      (m := M) hp hv1 fun v hv ↦ Nat.lt_irrefl M (hM i₁ k₁ r₁ M v hv)
    have hidxne : sockIdx4 i₂ k₂ r₂ M ≠ sockIdx4 i₁ k₁ r₁ M := fun h ↦ by
      obtain ⟨rfl, rfl, rfl, _⟩ := sockIdx4_injective h; exact hne rfl
    let d₂ := insert (ZFSet.pair (sockIdx4 i₂ k₂ r₂ M) (natZF 0)) d₁
    have hd₂d₁ := insert_mem_cohenSocksPoset (n := n) (i := i₂) (k := k₂) (r := r₂)
      (m := M) hd₁p.1 hv0 fun v hv ↦ (ZFSet.mem_insert_iff.mp hv).elim
        (fun hEq ↦ hidxne (ZFSet.pair_injective hEq).1)
        (fun hvp ↦ Nat.lt_irrefl M (hM _ _ _ _ v hvp))
    exact ⟨d₂, ZFSet.mem_sep.mpr ⟨hd₂d₁.1, M, ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert _ _),
      ZFSet.mem_insert _ _⟩, hP.2.2.2.1 d₂ hd₂d₁.1 d₁ hd₁p.1 p hp hd₂d₁.2 hd₁p.2⟩
  obtain ⟨d, hdG, hdD, _⟩ :=
    hG.exists_dense_below hZF hP hpM hleM hDM ZFSet.sep_subset hG.2.1 hDdense
  obtain ⟨hdP, m, hm1, hm2⟩ := ZFSet.mem_sep.mp hdD
  have hs1P :=
    singleton_pair_mem_cohenSocksPoset (n := n) (i := i₁) (k := k₁) (r := r₁) (m := m) hv1
  have hs1G : {ZFSet.pair (sockIdx4 i₁ k₁ r₁ m) (natZF 1)} ∈ G := hG.2.2.1 d hdG _ hs1P
    (pair_mem_cohenSocksLe_iff.mpr ⟨hdP, hs1P, fun _ hz ↦ (ZFSet.mem_singleton.mp hz) ▸ hm1⟩)
  have hmVal : natZF m ∈ ZFSet.nameVal G (realName n i₁ k₁ r₁) := ZFSet.mem_nameVal_iff.mpr
    ⟨_, _, hs1G, mem_realName_iff.mpr ⟨m, rfl⟩, ZFSet.nameVal_checkName hG.2.1 (natZF m)⟩
  intro hEq; rw [hEq] at hmVal; obtain ⟨_, s, hsG, hmem, hval⟩ := ZFSet.mem_nameVal_iff.mp hmVal
  obtain ⟨m', hPair⟩ := mem_realName_iff.mp hmem; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hPair
  rw [ZFSet.nameVal_checkName hG.2.1] at hval; rw [natZF_injective hval] at hsG
  obtain ⟨q, hqG, hqd, hqs⟩ := hG.2.2.2.1 d hdG _ hsG
  exact absurd (natZF_injective ((mem_cohenSocksPoset_iff.mp (hG.1 q hqG)).2.2.2 _ _ _
    ((pair_mem_cohenSocksLe_iff.mp hqd).2.2 hm2)
    ((pair_mem_cohenSocksLe_iff.mp hqs).2.2 (ZFSet.mem_singleton.mpr rfl)))) (by omega)

/-- Distinct `(i, k)` pairs evaluate to distinct socks in every generic extension. -/
theorem sockName_val_ne {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G)
    {i₁ i₂ : ℕ} {k₁ k₂ : Fin n} (hne : (i₁, k₁) ≠ (i₂, k₂)) :
    ZFSet.nameVal G (sockName n i₁ k₁) ≠ ZFSet.nameVal G (sockName n i₂ k₂) := by
  intro hEq
  have h0 : ZFSet.nameVal G (realName n i₁ k₁ 0) ∈ ZFSet.nameVal G (sockName n i₁ k₁) :=
    (mem_nameVal_sockName_iff hG).mpr ⟨0, rfl⟩
  rw [hEq] at h0; obtain ⟨r₂, hr₂⟩ := (mem_nameVal_sockName_iff hG).mp h0
  exact realName_val_ne hZF hG (fun h ↦ hne (by obtain ⟨rfl, rfl, _⟩ := h; rfl)) hr₂

private lemma pairM_symSubmodel_iff {C : ZFClass.{0}} (hC : C.IsTransitiveClass)
    (a b p : ZFSet.classSubstructure (C : Set ZFSet.{0})) :
    PairM a b p ↔ (p : ZFSet.{0}) = ZFSet.pair (a : ZFSet.{0}) (b : ZFSet.{0}) := by
  have instTr : ZFSet.IsTransitiveClass (C : Set ZFSet.{0}) := ⟨hC⟩; rw [pairM_iff]; constructor
  · rintro ⟨u, v, hu, hv, hp⟩
    simp only [relMem_classSubstructure_iff, Subtype.ext_iff] at hu hv hp
    rw [(ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair (M := C) u.2 v.2 p.2).1
        fun w hw ↦ hp ⟨w, hw⟩,
      (ZFSet.IsTransitiveClass.forall_mem_iff_eq_iff_eq_singleton (M := C) a.2 u.2).1
        fun w hw ↦ hu ⟨w, hw⟩,
      (ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair (M := C) a.2 b.2 v.2).1
        fun w hw ↦ hv ⟨w, hw⟩, ZFSet.pair]
  · intro h; refine ⟨⟨_, hC.mem_of_mem (h ▸ p.2) (ZFSet.mem_insert _ _)⟩,
      ⟨_, hC.mem_of_mem (h ▸ p.2) (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))⟩,
      fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp only [relMem_classSubstructure_iff,
        ZFSet.mem_singleton, h, ZFSet.pair, ZFSet.mem_insert_iff, Subtype.ext_iff]

private lemma hasPairM_symSubmodel_iff {C : ZFClass.{0}} (hC : C.IsTransitiveClass)
    (f a b : ZFSet.classSubstructure (C : Set ZFSet.{0})) :
    HasPairM f a b ↔ ZFSet.pair (a : ZFSet.{0}) (b : ZFSet.{0}) ∈ (f : ZFSet.{0}) := by
  rw [hasPairM_iff]
  exact ⟨fun ⟨p, hpf, hp⟩ ↦ (pairM_symSubmodel_iff hC a b p).mp hp ▸
      (relMem_classSubstructure_iff p f).mp hpf,
    fun h ↦ ⟨⟨_, hC.mem_of_mem f.2 h⟩, (relMem_classSubstructure_iff _ f).mpr h,
      (pairM_symSubmodel_iff hC a b _).mpr rfl⟩⟩

private lemma natM_natZF {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) (k : ℕ) :
    NatM k (⟨natZF k, natZF_mem_symSubmodel hZF hG k⟩ :
      ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})) := by
  induction k with
  | zero => rw [natM_zero_iff, emptyM_iff]; intro z
            simp [relMem_classSubstructure_iff, ZFSet.notMem_empty]
  | succ k ih =>
    rw [natM_succ_iff]; refine ⟨⟨natZF k, natZF_mem_symSubmodel hZF hG k⟩, ih, ?_⟩
    rw [succM_iff]; intro z; simp only [relMem_classSubstructure_iff, natZF_succ,
      ZFSet.mem_insert_iff, Subtype.ext_iff, or_comm]

private lemma omegaM_symSubmodel {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    OmegaM (⟨ZFSet.omega.{0}, omega_mem_symSubmodel hZF hG⟩ :
      ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})) := by
  have htrG := symSubmodel_isTransitiveClass (n := n) hZF.isTransitiveClass G
  rw [omegaM_iff]; intro z; rw [relMem_classSubstructure_iff]; constructor
  · intro hz; obtain ⟨k, hk⟩ := mem_omega_iff_exists_natZF.mp hz
    exact (Subtype.ext hk : z = ⟨natZF k, natZF_mem_symSubmodel hZF hG k⟩) ▸
      isFiniteOrdinal_of_nat (natM_natZF hZF hG k)
  · suffices ∀ x : ZFSet.{0}, ∀ hx : x ∈ symSubmodel n M₀ G, IsFiniteOrdinalM
        (⟨x, hx⟩ : ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})) →
        x ∈ ZFSet.omega.{0} from this z.1 z.2
    intro x
    induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{0}))).induction
        with | h x ih =>
      intro hx hfin
      have hfin' := (realize_isFiniteOrdinalFormula_iff _).mp ((isFiniteOrdinalM_def _).mp hfin)
      rcases hfin'.2.1 with hempty | ⟨y, hyx, hysucc⟩
      · exact (ZFSet.ext fun w ↦ ⟨fun hw ↦ (hempty ⟨w, htrG.mem_of_mem hx hw⟩ hw).elim,
          fun hw ↦ (ZFSet.notMem_empty w hw).elim⟩) ▸ ZFSet.omega_zero
      · have hyω := ih y.1 (ZFSet.rank_lt_of_mem hyx) y.2
          (isFiniteOrdinal_mem hfin ((relMem_iff _ _).mpr hyx))
        have hsucc := (realize_isSuccFormula_iff y ⟨x, hx⟩).mp hysucc
        have hxEq : x = insert y.1 y.1 := ZFSet.ext fun w ↦ by
          rw [ZFSet.mem_insert_iff, or_comm]
          exact ⟨fun hw ↦ by simpa only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero,
              Matrix.cons_val_one, Subtype.ext_iff] using (hsucc ⟨w, htrG.mem_of_mem hx hw⟩).mp hw,
            fun hw ↦ (hsucc ⟨w, hw.elim (htrG.mem_of_mem y.2) (· ▸ y.2)⟩).mpr
              (hw.imp id Subtype.ext)⟩
        exact hxEq ▸ ZFSet.omega_succ hyω

private lemma nameVal_mem_symSubmodel {n : ℕ} {M₀ : ZFClass.{0}} {G : Set ZFSet.{0}}
    {τ : ZFSet.{0}} (hτM : τ ∈ M₀) (hτHS : IsHS n τ) : ZFSet.nameVal G τ ∈ symSubmodel n M₀ G :=
  mem_symSubmodel_iff.mpr ⟨τ, hτM, hτHS, rfl⟩

/-- Inside `symSubmodel n M₀ G`, `bundleName n` realizes an `n`-sock bundle over `ω`. -/
theorem bundle_sockBundleM {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    let S := ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})
    let nM : S := ⟨natZF n, natZF_mem_symSubmodel hZF hG n⟩
    let ωM : S := ⟨ZFSet.omega.{0}, omega_mem_symSubmodel hZF hG⟩
    let BM : S := ⟨ZFSet.nameVal G (bundleName n),
      mem_symSubmodel_iff.mpr ⟨bundleName n, bundleName_mem hZF n, isHS_bundleName n, rfl⟩⟩
    SockBundleM nM ωM BM := by
  intro S nM ωM BM; have htrG := symSubmodel_isTransitiveClass (n := n) hZF.isTransitiveClass G
  have : S ⊨ zfTheory := symSubmodel_models_zfTheory hZF hG
  have hBun {a x : S} (h : HasPairM BM a x) :
      ∃ i : ℕ, a.1 = natZF i ∧ x.1 = ZFSet.nameVal G (pairName n i) := by
    rw [hasPairM_symSubmodel_iff htrG] at h
    exact let ⟨i, hi⟩ := (mem_nameVal_bundleName_iff hG).mp h; ⟨i, ZFSet.pair_injective hi⟩
  rw [sockBundleM_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨i, hi⟩ :=
      (mem_nameVal_bundleName_iff hG).mp ((relMem_classSubstructure_iff _ _).mp hp)
    exact ⟨⟨natZF i, natZF_mem_symSubmodel hZF hG i⟩, (relMem_classSubstructure_iff _ ωM).mpr
      (natZF_mem_omega i), ⟨_, nameVal_mem_symSubmodel (pairName_mem hZF n i) (isHS_pairName n i)⟩,
      (pairM_symSubmodel_iff htrG _ _ p).mpr hi⟩
  · intro a ha; obtain ⟨i, hi⟩ :=
      mem_omega_iff_exists_natZF.mp ((relMem_classSubstructure_iff _ _).mp ha)
    exact ⟨⟨_, nameVal_mem_symSubmodel (pairName_mem hZF n i) (isHS_pairName n i)⟩,
      (hasPairM_symSubmodel_iff htrG _ _ _).mpr
        ((mem_nameVal_bundleName_iff hG).mpr ⟨i, by rw [hi]⟩)⟩
  · intro a _ x₁ x₂ h1 h2; obtain ⟨i₁, ea₁, ex₁⟩ := hBun h1; obtain ⟨i₂, ea₂, ex₂⟩ := hBun h2
    obtain rfl := natZF_injective (ea₁.symm.trans ea₂); exact Subtype.ext (ex₁.trans ex₂.symm)
  · intro a₁ _ a₂ _ hne x₁ x₂ h1 h2 z hz₁ hz₂; rw [relMem_classSubstructure_iff] at hz₁ hz₂
    obtain ⟨i₁, ea₁, ex₁⟩ := hBun h1; obtain ⟨i₂, ea₂, ex₂⟩ := hBun h2
    have hiNe : i₁ ≠ i₂ := fun h ↦ hne (Subtype.ext (ea₁.trans (h ▸ ea₂.symm)))
    rw [ex₁] at hz₁; rw [ex₂] at hz₂
    obtain ⟨k₁, hk₁⟩ := (mem_nameVal_pairName_iff hG).mp hz₁
    obtain ⟨k₂, hk₂⟩ := (mem_nameVal_pairName_iff hG).mp hz₂
    exact sockName_val_ne hZF hG (fun h ↦ hiNe (Prod.ext_iff.mp h).1) (hk₁.symm.trans hk₂)
  · intro a _ x hx; obtain ⟨i, _, hxEq⟩ := hBun hx
    let fM : S := ⟨ZFSet.nameVal G (fiberEnumName n i),
      nameVal_mem_symSubmodel (fiberEnumName_mem hZF n i) (isHS_fiberEnumName n i)⟩
    let skM (k : Fin n) : S := ⟨ZFSet.nameVal G (sockName n i k),
      nameVal_mem_symSubmodel (sockName_mem hZF n i k) (isHS_sockName n i k)⟩
    have hskX (k : Fin n) : RelMem (skM k) x := by
      rw [relMem_classSubstructure_iff, hxEq]; exact (mem_nameVal_pairName_iff hG).mpr ⟨k, rfl⟩
    have hFib {b y : S} (h : HasPairM fM b y) :
        ∃ k : Fin n, b.1 = natZF k.1 ∧ y.1 = ZFSet.nameVal G (sockName n i k) := by
      rw [hasPairM_symSubmodel_iff htrG] at h
      exact let ⟨k, hk⟩ := (mem_nameVal_fiberEnumName_iff hG).mp h; ⟨k, ZFSet.pair_injective hk⟩
    refine zf_bij_symm (equinM_iff nM x |>.mpr ⟨fM, (bijectionM_iff nM x fM).mpr
      ⟨(funcOnM_iff nM x fM).mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩)
    · intro p hp; obtain ⟨k, hk⟩ :=
        (mem_nameVal_fiberEnumName_iff hG).mp ((relMem_classSubstructure_iff _ _).mp hp)
      exact ⟨⟨_, natZF_mem_symSubmodel hZF hG k.1⟩, (relMem_classSubstructure_iff _ nM).mpr
        (natZF_mem_iff.mpr k.2), skM k, hskX k, (pairM_symSubmodel_iff htrG _ _ p).mpr hk⟩
    · intro b hb; obtain ⟨k, hk⟩ :=
        mem_natZF_iff_exists_fin.mp ((relMem_classSubstructure_iff _ _).mp hb)
      exact ⟨skM k, hskX k, (hasPairM_symSubmodel_iff htrG _ _ _).mpr
        ((mem_nameVal_fiberEnumName_iff hG).mpr ⟨k, by rw [hk]⟩)⟩
    · intro b _ y₁ _ y₂ _ h1 h2; obtain ⟨k₁, eb₁, ey₁⟩ := hFib h1; obtain ⟨k₂, eb₂, ey₂⟩ := hFib h2
      obtain rfl := Fin.ext (natZF_injective (eb₁.symm.trans eb₂))
      exact Subtype.ext (ey₁.trans ey₂.symm)
    · intro b₁ _ b₂ _ y _ h1 h2; obtain ⟨k₁, eb₁, ey₁⟩ := hFib h1; obtain ⟨k₂, eb₂, ey₂⟩ := hFib h2
      have hkEq : k₁ = k₂ := by_contra fun hne ↦
        sockName_val_ne hZF hG (fun h ↦ hne (Prod.ext_iff.mp h).2) (ey₁.symm.trans ey₂)
      rw [hkEq] at eb₁; exact Subtype.ext (eb₁.trans eb₂.symm)
    · intro y hy; rw [relMem_classSubstructure_iff, hxEq] at hy
      obtain ⟨k, hk⟩ := (mem_nameVal_pairName_iff hG).mp hy
      exact ⟨⟨natZF k.1, natZF_mem_symSubmodel hZF hG k.1⟩, (relMem_classSubstructure_iff _ nM).mpr
        (natZF_mem_iff.mpr k.2), (hasPairM_symSubmodel_iff htrG _ _ _).mpr
        ((mem_nameVal_fiberEnumName_iff hG).mpr ⟨k, by rw [hk]⟩)⟩

/-- Inside `symSubmodel n M₀ G`, `unionName n` is the indexed union of `bundleName n` over `ω`. -/
theorem union_familyUnionM {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    let S := ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})
    let ωM : S := ⟨ZFSet.omega.{0}, omega_mem_symSubmodel hZF hG⟩
    let BM : S := ⟨ZFSet.nameVal G (bundleName n),
      mem_symSubmodel_iff.mpr ⟨bundleName n, bundleName_mem hZF n, isHS_bundleName n, rfl⟩⟩
    let UM : S := ⟨ZFSet.nameVal G (unionName n),
      mem_symSubmodel_iff.mpr ⟨unionName n, unionName_mem hZF n, isHS_unionName n, rfl⟩⟩
    FamilyUnionM ωM BM UM := by
  intro S ωM BM UM; have htrG := symSubmodel_isTransitiveClass (n := n) hZF.isTransitiveClass G
  rw [familyUnionM_iff]; intro z; rw [relMem_classSubstructure_iff, mem_nameVal_unionName_iff hG]
  constructor
  · rintro ⟨i, k, hzk⟩
    exact ⟨⟨natZF i, natZF_mem_symSubmodel hZF hG i⟩, (relMem_classSubstructure_iff _ ωM).mpr
      (natZF_mem_omega i), ⟨_, nameVal_mem_symSubmodel (pairName_mem hZF n i) (isHS_pairName n i)⟩,
      (hasPairM_symSubmodel_iff htrG _ _ _).mpr ((mem_nameVal_bundleName_iff hG).mpr ⟨i, rfl⟩),
      by rw [relMem_classSubstructure_iff, hzk]; exact (mem_nameVal_pairName_iff hG).mpr ⟨k, rfl⟩⟩
  · rintro ⟨a, _, x, hax, hzx⟩; rw [hasPairM_symSubmodel_iff htrG] at hax
    rw [relMem_classSubstructure_iff] at hzx
    obtain ⟨i, hi⟩ := (mem_nameVal_bundleName_iff hG).mp hax
    rw [(ZFSet.pair_injective hi).2] at hzx
    exact let ⟨k, hk⟩ := (mem_nameVal_pairName_iff hG).mp hzx; ⟨i, k, hk⟩

/-- Inside `symSubmodel n M₀ G`, `unionName n` is weakly `n`-divisible. -/
theorem isWeaklyDivisibleM_unionName_symSubmodel {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    let S := ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})
    let nM : S := ⟨natZF n, natZF_mem_symSubmodel hZF hG n⟩
    let UM : S := ⟨ZFSet.nameVal G (unionName n),
      mem_symSubmodel_iff.mpr ⟨unionName n, unionName_mem hZF n, isHS_unionName n, rfl⟩⟩
    IsWeaklyDivisibleM nM UM := by
  intro S nM UM; have : S ⊨ zfTheory := symSubmodel_models_zfTheory hZF hG
  exact (isWeaklyDivisibleM_iff nM UM).mpr ⟨⟨ZFSet.omega.{0}, omega_mem_symSubmodel hZF hG⟩,
    ⟨_, nameVal_mem_symSubmodel (bundleName_mem hZF n) (isHS_bundleName n)⟩,
    UM, bundle_sockBundleM hZF hG, union_familyUnionM hZF hG, zf_bij_refl UM⟩

/-! ### 4. Symmetry Generic-Extension Helpers and Failure of Countable Choice -/

private noncomputable def chkM {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (k : ℕ) : M₀ :=
  ⟨ZFSet.checkName cohenSocksOne (natZF k),
    hZF.stChckNam_mem (cohenSocksOne_mem hZF) (vOmega_subset_of_isZFModel hZF (natZF_mem_vOmega k))⟩

private lemma actNameM_chkM {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (g : GPerm n) (k : ℕ) :
    actNameM hZF g (chkM hZF k) = chkM hZF k :=
  Subtype.ext ((coe_actNameM hZF g _).trans (actName_checkName n g (natZF k)))

private noncomputable def sockM0 {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n i : ℕ) (k : Fin n) :
    M₀ := ⟨sockName n i k, sockName_mem hZF n i k⟩

private lemma actNameM_sockM0 {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (g : GPerm n)
    (i : ℕ) (k : Fin n) : actNameM hZF g (sockM0 hZF n i k) = sockM0 hZF n i (g.ρ i k) :=
  Subtype.ext ((coe_actNameM hZF g _).trans (actName_sockName g))

private lemma actNameM_swapPerm_fix {n i₀ R : ℕ} {k₀ k₁ : Fin n} {M₀ : ZFClass.{0}}
    (hZF : M₀.IsZFModel) {E : Finset (ℕ × Fin n × ℕ)} (hi₀ : ∀ t ∈ E, t.1 ≠ i₀)
    {τ : M₀} (hE : IsSym n E τ.1) : actNameM hZF (swapPerm n i₀ k₀ k₁ R) τ = τ :=
  Subtype.ext <| (coe_actNameM hZF _ _).trans
    (isSym_iff.mp hE _ (swapPerm_mem_fixSubgroup_of_ne hi₀))

private lemma forcesHS_empty_truth {n m : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G)
    (φ₀ : Language.setTheory.BoundedFormula Empty m) {xs : Fin m → M₀} (hHS : ∀ j, IsHS n (xs j).1)
    {xsG : Fin m → ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})}
    (hval : ∀ j, ZFSet.nameVal G (xs j).1 = (xsG j).1) : φ₀.Realize Empty.elim xsG ↔
      ∃ p ∈ G, ForcesHS n M₀ Empty.elim (setTheoryToSet.onBoundedFormula φ₀) p xs := by
  have h1 := realize_setTheoryToSet_classSubstructure_iff φ₀ Empty.elim xsG
  have h2 := forcesHS_truth_iff_of_val hZF hG (setTheoryToSet.onBoundedFormula φ₀) (v := Empty.elim)
    (fun e ↦ e.elim) (vG := Empty.elim) (fun e ↦ e.elim) hHS
    (xsG := fun j ↦ (⟨(xsG j).1, (xsG j).2⟩ : symSubmodel n M₀ G)) hval
  rw [show (fun a : Empty ↦ (⟨(Empty.elim a : ZFSet.classSubstructure
      (symSubmodel n M₀ G : Set ZFSet.{0})).1, (Empty.elim a : ZFSet.classSubstructure
        (symSubmodel n M₀ G : Set ZFSet.{0})).2⟩ : symSubmodel n M₀ G)) = Empty.elim
    from funext fun e ↦ e.elim] at h1
  exact h1.symm.trans h2

private lemma forcesHS_act_empty {n m : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (g : GPerm n)
    {φ₀ : Language.setTheory.BoundedFormula Empty m} {p : ZFSet.{0}} {xs : Fin m → M₀}
    (ys : Fin m → M₀) (hF : ForcesHS n M₀ Empty.elim (setTheoryToSet.onBoundedFormula φ₀) p xs)
    (hxs : actNameM hZF g ∘ xs = ys) :
    ForcesHS n M₀ Empty.elim (setTheoryToSet.onBoundedFormula φ₀) (actCond n g p) ys := by
  have h := (forcesHS_actName hZF g).mp hF
  rwa [show actNameM hZF g ∘ (Empty.elim : Empty → M₀) = Empty.elim
    from funext fun e ↦ e.elim, hxs] at h

private lemma funcFormula_hasPair_uniq {M : Type 1} [Language.setTheory.Structure M]
    {f x w₁ w₂ : M} (hf : isFunctionFormula.Realize Empty.elim ![f])
    (h1 : HasPairM f x w₁) (h2 : HasPairM f x w₂) : w₁ = w₂ := by
  obtain ⟨_, hsing⟩ := (realize_isFunctionFormula_iff f).mp hf
  obtain ⟨p₁, hp₁, hkp₁⟩ := (hasPairM_iff f x w₁).mp h1
  obtain ⟨p₂, hp₂, hkp₂⟩ := (hasPairM_iff f x w₂).mp h2
  exact hsing p₁ p₂ x w₁ x w₂ ((relMem_iff p₁ f).mp hp₁) ((relMem_iff p₂ f).mp hp₂)
    ((pairM_iff_realize x w₁ p₁).mp hkp₁) ((pairM_iff_realize x w₂ p₂).mp hkp₂) rfl

private lemma swapPerm_generic_split {n i₀ : ℕ} {k₀ k₁ : Fin n} {M₀ : ZFClass.{0}}
    (hM₀cnt : M₀.Countable) {p : ZFSet.{0}} (hp : p ∈ cohenSocksPoset n) :
    ∃ (R : ℕ) (G' : Set ZFSet.{0}),
      M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G' ∧
      p ∈ G' ∧ actCond n (swapPerm n i₀ k₀ k₁ R) p ∈ G' := by
  obtain ⟨R, hR⟩ := exists_r_bound_of_mem_cohenSocksPoset hp
  obtain ⟨hqP, hqp, hqgp⟩ :=
    compat_union_actCond_swapPerm (k₀ := k₀) (k₁ := k₁) hp fun k r m v hmem ↦ hR i₀ k r m v hmem
  obtain ⟨G', hqG', hG'⟩ :=
    ZFClass.exists_isGenericFilter_of_countable hM₀cnt (isZFForcingPoset_cohenSocks n) hqP
  exact ⟨R, G', hG', hG'.2.2.1 _ hqG' _ hp hqp, hG'.2.2.1 _ hqG' _ (actCond_mem_poset _ hp) hqgp⟩

private lemma not_provable_of_symSubmodel_refutes {n : ℕ} (σ : Language.setTheory.Sentence)
    (href : ∀ {M₀ : ZFClass.{0}}, M₀.IsZFModel → M₀.Countable → ∀ {G : Set ZFSet.{0}},
      M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G →
      ¬ (ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0}) ⊨ σ)) :
    ¬ Theory.Provable zfTheory σ := by
  intro hProv; obtain ⟨M₀, _, _, hZFC, hcnt⟩ := exists_countable_transitive_isZFCModel
  have hZF := hZFC.isZFModel
  obtain ⟨G, _, hG⟩ := ZFClass.exists_isGenericFilter_of_countable hcnt
    (isZFForcingPoset_cohenSocks n) (isZFForcingPoset_cohenSocks n).1
  have : ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0}) ⊨ zfTheory :=
    symSubmodel_models_zfTheory hZF hG
  have : Nonempty (ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})) :=
    ⟨⟨∅, checkName_mem_symSubmodel hZF hG hZF.isRudimentaryClosed.empty_mem⟩⟩
  exact href hZF hcnt hG (hProv.models.realize_sentence _)

private lemma forcesHS_pair3Ex {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G)
    (τc : M₀) (hcHS : IsHS n τc.1) {i : ℕ} {k : Fin n}
    {S : Language.setTheory.Substructure ZFSet.{0}}
    (hS : S = ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})) {c b d : S}
    (hcVal : ZFSet.nameVal G τc.1 = c.1) (hbVal : natZF i = b.1)
    (hdVal : ZFSet.nameVal G (sockName n i k) = d.1) : (∃ p ∈ G, ForcesHS n M₀ Empty.elim
      (setTheoryToSet.onBoundedFormula
        (isFunctionFormula.substBound ![&0] ⊓ hasPairFormula.substBound ![&0, &1, &2]))
      p ![τc, chkM hZF i, sockM0 hZF n i k]) ↔
      isFunctionFormula.Realize Empty.elim ![c] ∧ HasPairM c b d := by
  subst hS
  let φ₀ : Language.setTheory.BoundedFormula Empty 3 :=
    isFunctionFormula.substBound ![&0] ⊓ hasPairFormula.substBound ![&0, &1, &2]
  refine (forcesHS_empty_truth hZF hG φ₀ (xs := ![τc, chkM hZF i, sockM0 hZF n i k])
    (fun j ↦ by fin_cases j <;> simp [chkM, sockM0, hcHS, isHS_checkName, isHS_sockName])
    (xsG := ![c, b, d]) (fun j ↦ by
      fin_cases j <;> dsimp only [chkM, sockM0]
      · exact hcVal
      · exact (ZFSet.nameVal_checkName hG.2.1 _).trans hbVal
      · exact hdVal)).symm.trans ?_
  simp only [φ₀, BoundedFormula.realize_inf, BoundedFormula.realize_substBound,
    hasPairM_iff_realize]
  exact and_congr (iff_of_eq (congrArg _ (funext fun j ↦ by fin_cases j; rfl)))
    (iff_of_eq (congrArg _ (funext fun j ↦ by fin_cases j <;> rfl)))

/-- For `1 < n`, countable choice for `n`-element sets fails in `symSubmodel n M₀ G`. -/
theorem not_countableChoiceForSize_symSubmodel {n : ℕ} (hn : 1 < n)
    {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (hM₀cnt : M₀.Countable) {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    ¬ (ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0}) ⊨
        countableChoiceForSizeSentence n) := by
  intro hCC; let S := ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})
  have htrG := symSubmodel_isTransitiveClass (n := n) hZF.isTransitiveClass G
  let ωM : S := ⟨ZFSet.omega.{0}, omega_mem_symSubmodel hZF hG⟩
  obtain ⟨c, hcFunc, hcChoice⟩ := (realize_countableChoiceForSizeSentence_iff S n).mp hCC
    ⟨natZF n, natZF_mem_symSubmodel hZF hG n⟩ (natM_natZF hZF hG n) ωM
    ⟨ZFSet.nameVal G (bundleName n), nameVal_mem_symSubmodel (bundleName_mem hZF n)
      (isHS_bundleName n)⟩ (omegaM_symSubmodel hZF hG) (bundle_sockBundleM hZF hG)
  obtain ⟨τc, hτcM, hτcHS, hτcVal⟩ := mem_symSubmodel_iff.mp c.2
  obtain ⟨Ec, hEc⟩ := hasFiniteSupport_iff.mp (isHS_iff.mp hτcHS).2
  let i₀ : ℕ := Ec.sup Prod.fst + 1
  have hi₀Ec : ∀ t ∈ Ec, t.1 ≠ i₀ := fun t ht ↦ by have := Finset.le_sup (f := Prod.fst) ht; omega
  let i₀M : S := ⟨natZF i₀, natZF_mem_symSubmodel hZF hG i₀⟩
  obtain ⟨y, hyc, hyMem⟩ :=
    hcChoice i₀M ((relMem_classSubstructure_iff _ ωM).mpr (natZF_mem_omega i₀))
  have hyPair := hyMem ⟨_, nameVal_mem_symSubmodel (pairName_mem hZF n i₀) (isHS_pairName n i₀)⟩
    ((hasPairM_symSubmodel_iff htrG _ _ _).mpr ((mem_nameVal_bundleName_iff hG).mpr ⟨i₀, rfl⟩))
  obtain ⟨k₀, hk₀⟩ :=
    (mem_nameVal_pairName_iff hG).mp ((relMem_classSubstructure_iff _ _).mp hyPair)
  let k₁ : Fin n := if k₀.1 = 0 then ⟨1, hn⟩ else ⟨0, Nat.zero_lt_of_lt hn⟩
  have hkNe : k₁ ≠ k₀ := fun h ↦ by
    dsimp only [k₁] at h; split_ifs at h with hz
    · exact one_ne_zero ((congrArg Fin.val h).trans hz)
    · exact hz (congrArg Fin.val h).symm
  let τcM : M₀ := ⟨τc, hτcM⟩
  obtain ⟨p, hpG, hpF⟩ :=
    (forcesHS_pair3Ex hZF hG τcM hτcHS rfl hτcVal rfl hk₀.symm).mpr ⟨hcFunc, hyc⟩
  obtain ⟨R, G', hG', hpG', hgpG'⟩ :=
    swapPerm_generic_split (i₀ := i₀) (k₀ := k₀) (k₁ := k₁) hM₀cnt (hG.1 p hpG)
  let g := swapPerm n i₀ k₀ k₁ R
  have hgτc : actNameM hZF g τcM = τcM := actNameM_swapPerm_fix hZF hi₀Ec hEc
  have hpF' := forcesHS_act_empty hZF g ![τcM, chkM hZF i₀, sockM0 hZF n i₀ k₁] hpF
    (by ext j; fin_cases j <;> simp [hgτc, actNameM_chkM, actNameM_sockM0, g, swapPerm_ρ_self])
  let S' := ZFSet.classSubstructure (symSubmodel n M₀ G' : Set ZFSet.{0})
  let c' : S' := ⟨ZFSet.nameVal G' τc, nameVal_mem_symSubmodel hτcM hτcHS⟩
  let i₀' : S' := ⟨natZF i₀, natZF_mem_symSubmodel hZF hG' i₀⟩
  let s' (k : Fin n) : S' := ⟨ZFSet.nameVal G' (sockName n i₀ k),
    nameVal_mem_symSubmodel (sockName_mem hZF n i₀ k) (isHS_sockName n i₀ k)⟩
  obtain ⟨hc'Func, hc'0⟩ := (forcesHS_pair3Ex hZF hG' τcM hτcHS rfl
    (c := c') (b := i₀') (d := s' k₀) rfl rfl rfl).mp ⟨p, hpG', hpF⟩
  obtain ⟨_, hc'1⟩ := (forcesHS_pair3Ex hZF hG' τcM hτcHS rfl
    (c := c') (b := i₀') (d := s' k₁) rfl rfl rfl).mp ⟨_, hgpG', hpF'⟩
  exact sockName_val_ne hZF hG' (fun h ↦ hkNe (Prod.ext_iff.mp h).2.symm)
    (congrArg Subtype.val (funcFormula_hasPair_uniq hc'Func hc'0 hc'1))

/-- For `1 < n`, $\mathrm{ZF}$ does not prove `countableChoiceForSizeSentence n`. -/
theorem not_provable_countableChoiceForSize {n : ℕ} (hn : 1 < n) :
    ¬ Theory.Provable zfTheory (countableChoiceForSizeSentence n) :=
  not_provable_of_symSubmodel_refutes _ fun {_} hZF hcnt {_} hG ↦
    not_countableChoiceForSize_symSubmodel hn hZF hcnt hG

/-! ### 5. Failure of Strong Divisibility for `n > 1` (Herrlich–Tachtsis Remark) -/

private lemma isFunctionFormula_of_funcOnM {M : Type 1} [Language.setTheory.Structure M]
    [M ⊨ zfTheory] {A B f : M} (hf : FuncOnM A B f) :
    isFunctionFormula.Realize Empty.elim ![f] := by
  rw [funcOnM_iff] at hf; exact (realize_isFunctionFormula_iff f).mpr
    ⟨fun p hp ↦ let ⟨a, _, b, _, h⟩ := hf.1 p ((relMem_iff p f).mpr hp)
       ⟨a, b, (pairM_iff_realize a b p).mp h⟩,
     fun p₁ p₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hk₁ hk₂ hxEq ↦ by
       have h1 := (pairM_iff_realize x₁ y₁ p₁).mpr hk₁
       have h2 := (pairM_iff_realize x₂ y₂ p₂).mpr hk₂; rw [hxEq] at h1
       obtain ⟨_, ha₁, _, hb₁, h1'⟩ := hf.1 p₁ ((relMem_iff p₁ f).mpr hp₁)
       obtain ⟨_, _, _, hb₂, h2'⟩ := hf.1 p₂ ((relMem_iff p₂ f).mpr hp₂)
       obtain ⟨hx₁, hy₁⟩ := zf_pair_inj h1 h1'; obtain ⟨_, hy₂⟩ := zf_pair_inj h2 h2'
       rw [← hx₁] at ha₁; rw [← hy₁] at hb₁; rw [← hy₂] at hb₂
       exact hf.2.2 x₂ ha₁ y₁ hb₁ y₂ hb₂
         ((hasPairM_iff f x₂ y₁).mpr ⟨p₁, (relMem_iff p₁ f).mpr hp₁, h1⟩)
         ((hasPairM_iff f x₂ y₂).mpr ⟨p₂, (relMem_iff p₂ f).mpr hp₂, h2⟩)⟩

private def φPair₀ : Language.setTheory.BoundedFormula Empty 4 :=
  isFunctionFormula.substBound ![&0] ⊓ ∃' (isKuratowskiPairFormula.substBound
    ![&2, &3, &4] ⊓ hasPairFormula.substBound ![&0, &1, &4])

private lemma realize_φPair₀_iff (M : Type 1) [Language.setTheory.Structure M] (f x b j : M) :
    φPair₀.Realize Empty.elim ![f, x, b, j] ↔
      isFunctionFormula.Realize Empty.elim ![f] ∧ ∃ w : M, PairM b j w ∧ HasPairM f x w := by
  simp only [φPair₀, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_substBound, pairM_iff_realize, hasPairM_iff_realize]
  refine and_congr (iff_of_eq (congrArg _ (funext fun r ↦ by fin_cases r; rfl)))
    (exists_congr fun w ↦ and_congr
      (iff_of_eq (congrArg _ (funext fun r ↦ by fin_cases r <;> rfl)))
      (iff_of_eq (congrArg _ (funext fun r ↦ by fin_cases r <;> rfl))))

private lemma hForcePair_symSubmodel {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G' : Set ZFSet.{0}}
    (hG' : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G')
    {τf : M₀} (hτfHS : IsHS n τf.1) {q₁ q₂ : ZFSet.{0}} (hq₁ : q₁ ∈ G') (hq₂ : q₂ ∈ G')
    {τx τb₁ τb₂ : M₀} (hτxHS : IsHS n τx.1) (hτb₁HS : IsHS n τb₁.1) (hτb₂HS : IsHS n τb₂.1)
    {j₁ j₂ : Fin n}
    (hF₁ : ForcesHS n M₀ Empty.elim (setTheoryToSet.onBoundedFormula φPair₀)
      q₁ ![τf, τx, τb₁, chkM hZF j₁.1])
    (hF₂ : ForcesHS n M₀ Empty.elim (setTheoryToSet.onBoundedFormula φPair₀)
      q₂ ![τf, τx, τb₂, chkM hZF j₂.1]) :
    ZFSet.nameVal G' τb₁.1 = ZFSet.nameVal G' τb₂.1 ∧ j₁ = j₂ := by
  let S' := ZFSet.classSubstructure (symSubmodel n M₀ G' : Set ZFSet.{0})
  have eval {q} (hq : q ∈ G') (τb : M₀) (hτb : IsHS n τb.1) (j : Fin n)
      (hF : ForcesHS n M₀ Empty.elim (setTheoryToSet.onBoundedFormula φPair₀) q
        ![τf, τx, τb, chkM hZF j.1]) : isFunctionFormula.Realize Empty.elim
        ![(⟨ZFSet.nameVal G' τf.1, nameVal_mem_symSubmodel τf.2 hτfHS⟩ : S')] ∧ ∃ w : S',
        PairM ⟨ZFSet.nameVal G' τb.1, nameVal_mem_symSubmodel τb.2 hτb⟩
          ⟨natZF j.1, natZF_mem_symSubmodel hZF hG' j.1⟩ w ∧ HasPairM
          ⟨ZFSet.nameVal G' τf.1, nameVal_mem_symSubmodel τf.2 hτfHS⟩
          ⟨ZFSet.nameVal G' τx.1, nameVal_mem_symSubmodel τx.2 hτxHS⟩ w :=
    (realize_φPair₀_iff ↥S' _ _ _ _).mp <| (forcesHS_empty_truth hZF hG' φPair₀
      (xs := ![τf, τx, τb, chkM hZF j.1])
      (fun r ↦ by fin_cases r <;> simp [chkM, hτfHS, hτxHS, hτb, isHS_checkName])
      (xsG := ![⟨ZFSet.nameVal G' τf.1, nameVal_mem_symSubmodel τf.2 hτfHS⟩,
        ⟨ZFSet.nameVal G' τx.1, nameVal_mem_symSubmodel τx.2 hτxHS⟩,
        ⟨ZFSet.nameVal G' τb.1, nameVal_mem_symSubmodel τb.2 hτb⟩,
        ⟨natZF j.1, natZF_mem_symSubmodel hZF hG' j.1⟩])
      (fun r ↦ by fin_cases r <;> dsimp only [chkM] <;>
        first | rfl | exact ZFSet.nameVal_checkName hG'.2.1 _)).mpr ⟨q, hq, hF⟩
  obtain ⟨hf'Func, w₁', hw₁'p, hw₁'f⟩ := eval hq₁ τb₁ hτb₁HS j₁ hF₁
  obtain ⟨_, w₂', hw₂'p, hw₂'f⟩ := eval hq₂ τb₂ hτb₂HS j₂ hF₂
  have hwEq := funcFormula_hasPair_uniq hf'Func hw₁'f hw₂'f
  rw [pairM_symSubmodel_iff (symSubmodel_isTransitiveClass (n := n) hZF.isTransitiveClass G')]
    at hw₁'p hw₂'p
  obtain ⟨hb, hj⟩ :=
    ZFSet.pair_injective (hw₁'p.symm.trans ((congrArg Subtype.val hwEq).trans hw₂'p))
  exact ⟨hb, Fin.ext (natZF_injective hj)⟩

private lemma forcesHS_pairEx {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G)
    (τf : M₀) (hτfHS : IsHS n τf.1) {i : ℕ} {k j : Fin n} (τb : M₀) (hτbHS : IsHS n τb.1)
    {S : Language.setTheory.Substructure ZFSet.{0}}
    (hS : S = ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0}))
    {f x b jM : S} (hfVal : ZFSet.nameVal G τf.1 = f.1)
    (hxVal : ZFSet.nameVal G (sockName n i k) = x.1) (hbVal : ZFSet.nameVal G τb.1 = b.1)
    (hjVal : natZF j.1 = jM.1) (hfn : isFunctionFormula.Realize Empty.elim ![f])
    (hhas : ∃ w : S, PairM b jM w ∧ HasPairM f x w) : ∃ p ∈ G, ForcesHS n M₀ Empty.elim
      (setTheoryToSet.onBoundedFormula φPair₀) p ![τf, sockM0 hZF n i k, τb, chkM hZF j.1] := by
  subst hS
  refine (forcesHS_empty_truth hZF hG φPair₀ (xs := ![τf, sockM0 hZF n i k, τb, chkM hZF j.1])
    (fun r ↦ by fin_cases r <;> simp [sockM0, chkM, hτfHS, hτbHS, isHS_sockName, isHS_checkName])
    (xsG := ![f, x, b, jM]) (fun r ↦ by
      fin_cases r <;> dsimp only [sockM0, chkM]
      · exact hfVal
      · exact hxVal
      · exact hbVal
      · exact (ZFSet.nameVal_checkName hG.2.1 _).trans hjVal)).mp
    ((realize_φPair₀_iff _ f x b jM).mpr ⟨hfn, hhas⟩)

/-- For `1 < n`, the generic union `unionName n` is not strongly `n`-divisible in
`symSubmodel n M₀ G`. -/
theorem not_isStronglyDivisibleM_unionName_symSubmodel {n : ℕ} (hn : 1 < n)
    {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (hM₀cnt : M₀.Countable) {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    let S := ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})
    let nM : S := ⟨natZF n, natZF_mem_symSubmodel hZF hG n⟩
    let UM : S := ⟨ZFSet.nameVal G (unionName n),
      mem_symSubmodel_iff.mpr ⟨unionName n, unionName_mem hZF n, isHS_unionName n, rfl⟩⟩
    ¬ IsStronglyDivisibleM nM UM := by
  intro S nM UM hStrong; have htrG := symSubmodel_isTransitiveClass (n := n) hZF.isTransitiveClass G
  have : S ⊨ zfTheory := symSubmodel_models_zfTheory hZF hG
  obtain ⟨B, P, hProd, hEquin⟩ := (isStronglyDivisibleM_iff nM UM).mp hStrong
  obtain ⟨f, hfBij⟩ := (equinM_iff UM P).mp hEquin; rw [bijectionM_iff] at hfBij
  have hfnFunc : isFunctionFormula.Realize Empty.elim ![f] := isFunctionFormula_of_funcOnM hfBij.1
  rw [funcOnM_iff] at hfBij
  obtain ⟨τf, hτfM, hτfHS, hτfVal⟩ := mem_symSubmodel_iff.mp f.2; let τfM : M₀ := ⟨τf, hτfM⟩
  obtain ⟨Ef, hEf⟩ := hasFiniteSupport_iff.mp (isHS_iff.mp hτfHS).2
  let i₀ : ℕ := Ef.sup Prod.fst + 1
  have hi₀Ef : ∀ t ∈ Ef, t.1 ≠ i₀ := fun t ht ↦ by have := Finset.le_sup (f := Prod.fst) ht; omega
  let sockM (i : ℕ) (k : Fin n) : S := ⟨ZFSet.nameVal G (sockName n i k),
    nameVal_mem_symSubmodel (sockName_mem hZF n i k) (isHS_sockName n i k)⟩
  have hsockU (i : ℕ) (k : Fin n) : RelMem (sockM i k) UM :=
    (relMem_classSubstructure_iff _ _).mpr ((mem_nameVal_unionName_iff hG).mpr ⟨i, k, rfl⟩)
  let k₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩
  obtain ⟨w₀, hw₀P, hw₀f⟩ := hfBij.1.2.1 (sockM i₀ k₀) (hsockU i₀ k₀)
  obtain ⟨b₀, hb₀B, j₀M, hj₀n, hj₀pair⟩ := (prodM_iff B nM P).mp hProd |>.2 w₀ hw₀P
  obtain ⟨j₀, hj₀Eq⟩ :=
    mem_natZF_iff_exists_fin.mp ((relMem_classSubstructure_iff j₀M nM).mp hj₀n)
  obtain ⟨τb₀, hτb₀M, hτb₀HS, hτb₀Val⟩ := mem_symSubmodel_iff.mp b₀.2
  have hj₀M : j₀M = ⟨natZF j₀.1, natZF_mem_symSubmodel hZF hG j₀.1⟩ := Subtype.ext hj₀Eq
  have hw₀' : PairM b₀ ⟨natZF j₀.1, natZF_mem_symSubmodel hZF hG j₀.1⟩ w₀ := hj₀M ▸ hj₀pair
  by_cases hCase : ∀ k : Fin n, ∃ j : Fin n, ∃ w : S,
      PairM b₀ ⟨natZF j.1, natZF_mem_symSubmodel hZF hG j.1⟩ w ∧ HasPairM f (sockM i₀ k) w
  · let k₁ : Fin n := ⟨1, hn⟩
    have hkNe : k₁ ≠ k₀ := fun h ↦ by have hv : (1 : ℕ) = 0 := congrArg Fin.val h; omega
    obtain ⟨j₁, w₁, hw₁pair, hw₁f⟩ := hCase k₁
    have hjNe : j₁ ≠ j₀ := fun hEq ↦ sockName_val_ne hZF hG
      (fun h ↦ hkNe (Prod.ext_iff.mp h).2) (congrArg Subtype.val <| hfBij.2.1 (sockM i₀ k₁)
        (hsockU i₀ k₁) (sockM i₀ k₀) (hsockU i₀ k₀) w₁ (zf_pair_uniq (hEq ▸ hw₁pair) hw₀' ▸ hw₀P)
        hw₁f (zf_pair_uniq (hEq ▸ hw₁pair) hw₀' ▸ hw₀f))
    obtain ⟨p₀, hp₀G, hp₀F⟩ := forcesHS_pairEx hZF hG τfM hτfHS ⟨τb₀, hτb₀M⟩ hτb₀HS
      rfl hτfVal rfl hτb₀Val rfl hfnFunc ⟨w₀, hw₀', hw₀f⟩
    obtain ⟨p₁, hp₁G, hp₁F⟩ := forcesHS_pairEx hZF hG τfM hτfHS ⟨τb₀, hτb₀M⟩ hτb₀HS
      rfl hτfVal rfl hτb₀Val rfl hfnFunc ⟨w₁, hw₁pair, hw₁f⟩
    obtain ⟨p, hpG, hpp₀, hpp₁⟩ := hG.2.2.2.1 p₀ hp₀G p₁ hp₁G
    obtain ⟨R, G', hG', hpG', hgpG'⟩ :=
      swapPerm_generic_split (i₀ := i₀) (k₀ := k₀) (k₁ := k₁) hM₀cnt (hG.1 p hpG)
    let g := swapPerm n i₀ k₀ k₁ R
    have hgτf : actNameM hZF g τfM = τfM := actNameM_swapPerm_fix hZF hi₀Ef hEf
    exact hjNe (hForcePair_symSubmodel hZF hG' hτfHS hpG' hgpG' (isHS_sockName n i₀ k₀) hτb₀HS
      ((coe_actNameM hZF g _).symm ▸ isHS_actName g hτb₀HS) (hp₀F.mono (hG.1 p hpG) hpp₀)
      (forcesHS_act_empty hZF g
        ![τfM, sockM0 hZF n i₀ k₀, actNameM hZF g ⟨τb₀, hτb₀M⟩, chkM hZF j₁.1]
        (hp₁F.mono (hG.1 p hpG) hpp₁) (by ext r; fin_cases r <;>
          simp [hgτf, actNameM_sockM0, actNameM_chkM, g, swapPerm_ρ_self]))).2.symm
  · push Not at hCase; obtain ⟨k₁, hk₁⟩ := hCase
    obtain ⟨w₁, hw₁P, hw₁f⟩ := hfBij.1.2.1 (sockM i₀ k₁) (hsockU i₀ k₁)
    obtain ⟨b₁, _, j₁M, hj₁n, hj₁pair⟩ := (prodM_iff B nM P).mp hProd |>.2 w₁ hw₁P
    obtain ⟨j₁, hj₁Eq⟩ :=
      mem_natZF_iff_exists_fin.mp ((relMem_classSubstructure_iff j₁M nM).mp hj₁n)
    have hj₁M : j₁M = ⟨natZF j₁.1, natZF_mem_symSubmodel hZF hG j₁.1⟩ := Subtype.ext hj₁Eq
    have hbNe : b₁ ≠ b₀ := fun h ↦ hk₁ j₁ w₁ (h ▸ hj₁M ▸ hj₁pair) hw₁f
    obtain ⟨τb₁, hτb₁M, hτb₁HS, hτb₁Val⟩ := mem_symSubmodel_iff.mp b₁.2
    have hwP (r : Fin n) : ∃ w, RelMem w P ∧
        PairM b₀ ⟨natZF r.1, natZF_mem_symSubmodel hZF hG r.1⟩ w := (hasPairM_iff P b₀ _).mp
      ((prodM_iff B nM P).mp hProd |>.1 b₀ hb₀B ⟨natZF r.1, natZF_mem_symSubmodel hZF hG r.1⟩
        ((relMem_classSubstructure_iff _ nM).mpr (natZF_mem_iff.mpr r.2)))
    have hPre (j : Fin n) : ∃ y : S, RelMem y UM ∧ ∃ w : S,
        PairM b₀ ⟨natZF j.1, natZF_mem_symSubmodel hZF hG j.1⟩ w ∧ HasPairM f y w :=
      let ⟨w, hwf, hwp⟩ := hwP j; let ⟨y, hyU, hyf⟩ := hfBij.2.2 w hwf; ⟨y, hyU, w, hwp, hyf⟩
    have hyFnInj : Function.Injective (fun j ↦ (hPre j).choose) := fun j a hEq ↦ by
      obtain ⟨wj, hwjp, hwjf⟩ := (hPre j).choose_spec.2
      obtain ⟨wa, hwap, hwaf⟩ := (hPre a).choose_spec.2
      have hP (r : Fin n) {wr : S}
          (hwr : PairM b₀ ⟨natZF r.1, natZF_mem_symSubmodel hZF hG r.1⟩ wr) :
          RelMem wr P := let ⟨_, hP, hp⟩ := hwP r; zf_pair_uniq hwr hp ▸ hP
      have hwaf' : HasPairM f (hPre j).choose wa := (hasPairM_symSubmodel_iff htrG _ _ _).mpr
        ((Subtype.ext_iff.mp hEq).symm ▸ (hasPairM_symSubmodel_iff htrG _ _ _).mp hwaf)
      have hwEq := hfBij.1.2.2 _ (hPre j).choose_spec.1 wj (hP j hwjp) wa (hP a hwap) hwjf hwaf'
      exact Fin.ext (natZF_injective (congrArg Subtype.val
        (zf_pair_inj ((pairM_symSubmodel_iff htrG _ _ _).mpr
          (hwEq ▸ (pairM_symSubmodel_iff htrG _ _ _).mp hwjp)) hwap).2))
    have hidx (j : Fin n) : ∃ i k, ((hPre j).choose).1 = ZFSet.nameVal G (sockName n i k) :=
      (mem_nameVal_unionName_iff hG).mp
        ((relMem_classSubstructure_iff _ _).mp (hPre j).choose_spec.1)
    have hExOut : ∃ j₂ : Fin n, (hidx j₂).choose ≠ i₀ := by
      by_contra! hall
      let kOf (j : Fin n) : Fin n := (hidx j).choose_spec.choose
      have hkOf (j : Fin n) : ((hPre j).choose).1 = ZFSet.nameVal G (sockName n i₀ (kOf j)) := by
        rw [← hall j]; exact (hidx j).choose_spec.choose_spec
      obtain ⟨j, hj⟩ := (Finite.injective_iff_bijective.mp fun j a hEq ↦ hyFnInj <| Subtype.ext <|
        (hkOf j).trans ((congrArg (fun k ↦ ZFSet.nameVal G (sockName n i₀ k)) hEq).trans
          (hkOf a).symm)).2 k₁
      obtain ⟨w, hwp, hwf⟩ := (hPre j).choose_spec.2
      have hMem : ZFSet.pair (ZFSet.nameVal G (sockName n i₀ k₁)) w.1 ∈ f.1 := by
        rw [← hj, ← hkOf j]; exact (hasPairM_symSubmodel_iff htrG _ _ _).mp hwf
      exact hk₁ j w hwp ((hasPairM_symSubmodel_iff htrG _ _ _).mpr hMem)
    obtain ⟨j₂, hi₁ne⟩ := hExOut
    let i₁ : ℕ := (hidx j₂).choose; let k₂ : Fin n := (hidx j₂).choose_spec.choose
    obtain ⟨w₂, hw₂pair, hw₂f⟩ := (hPre j₂).choose_spec.2
    have hw₂f' : HasPairM f (sockM i₁ k₂) w₂ := (hasPairM_symSubmodel_iff htrG _ _ _).mpr <| by
      have hSpec := (hidx j₂).choose_spec.choose_spec
      change ZFSet.pair (ZFSet.nameVal G (sockName n i₁ k₂)) w₂.1 ∈ f.1
      rw [← hSpec]; exact (hasPairM_symSubmodel_iff htrG _ _ _).mp hw₂f
    let φNe₀ : Language.setTheory.BoundedFormula Empty 2 := ∼(&0 =' &1)
    obtain ⟨p₁, hp₁G, hp₁F⟩ := (forcesHS_empty_truth hZF hG φNe₀
      (xs := ![⟨τb₀, hτb₀M⟩, ⟨τb₁, hτb₁M⟩]) (fun r ↦ by fin_cases r <;> simp [hτb₀HS, hτb₁HS])
      (xsG := ![b₀, b₁]) (fun r ↦ by fin_cases r <;> simp [hτb₀Val, hτb₁Val])).mp
      (by simpa [φNe₀] using hbNe.symm)
    obtain ⟨p₂, hp₂G, hp₂F⟩ := forcesHS_pairEx hZF hG τfM hτfHS ⟨τb₁, hτb₁M⟩ hτb₁HS
      rfl hτfVal rfl hτb₁Val rfl hfnFunc ⟨w₁, hj₁M ▸ hj₁pair, hw₁f⟩
    obtain ⟨p₃, hp₃G, hp₃F⟩ := forcesHS_pairEx hZF hG τfM hτfHS ⟨τb₀, hτb₀M⟩ hτb₀HS
      rfl hτfVal rfl hτb₀Val rfl hfnFunc ⟨w₂, hw₂pair, hw₂f'⟩
    obtain ⟨p₄, hp₄G, hp₄F⟩ := forcesHS_pairEx hZF hG τfM hτfHS ⟨τb₀, hτb₀M⟩ hτb₀HS
      rfl hτfVal rfl hτb₀Val rfl hfnFunc ⟨w₀, hw₀', hw₀f⟩
    obtain ⟨p₁₂, hp₁₂G, hp₁₂_1, hp₁₂_2⟩ := hG.2.2.2.1 p₁ hp₁G p₂ hp₂G
    obtain ⟨p₃₄, hp₃₄G, hp₃₄_3, hp₃₄_4⟩ := hG.2.2.2.1 p₃ hp₃G p₄ hp₄G
    obtain ⟨p, hpG, hp_12, hp_34⟩ := hG.2.2.2.1 p₁₂ hp₁₂G p₃₄ hp₃₄G
    have hpP := hG.1 p hpG; have hP := isZFForcingPoset_cohenSocks n
    have hMon {q r : ZFSet.{0}} (hqG : q ∈ G) (hrG : r ∈ G)
        (hrq : ZFSet.pair r q ∈ cohenSocksLe n) (hpr : ZFSet.pair p r ∈ cohenSocksLe n)
        {k : ℕ} {ψ : Language.set.BoundedFormula Empty k} {ys : Fin k → M₀}
        (hF : ForcesHS n M₀ Empty.elim ψ q ys) : ForcesHS n M₀ Empty.elim ψ p ys :=
      hF.mono hpP (hP.2.2.2.1 _ hpP _ (hG.1 _ hrG) _ (hG.1 _ hqG) hpr hrq)
    obtain ⟨R, G', hG', hpG', hgpG'⟩ :=
      swapPerm_generic_split (i₀ := i₀) (k₀ := k₀) (k₁ := k₁) hM₀cnt hpP
    let g := swapPerm n i₀ k₀ k₁ R
    have hgτf : actNameM hZF g τfM = τfM := actNameM_swapPerm_fix hZF hi₀Ef hEf
    let S' := ZFSet.classSubstructure (symSubmodel n M₀ G' : Set ZFSet.{0})
    have hNe' : (⟨ZFSet.nameVal G' τb₀, nameVal_mem_symSubmodel hτb₀M hτb₀HS⟩ : S').1 ≠
        (⟨ZFSet.nameVal G' τb₁, nameVal_mem_symSubmodel hτb₁M hτb₁HS⟩ : S').1 := fun h ↦ by
      simpa [φNe₀] using ((forcesHS_empty_truth hZF hG' φNe₀ (xs := ![⟨τb₀, hτb₀M⟩, ⟨τb₁, hτb₁M⟩])
        (fun r ↦ by fin_cases r <;> simp [hτb₀HS, hτb₁HS])
        (xsG := ![⟨ZFSet.nameVal G' τb₀, nameVal_mem_symSubmodel hτb₀M hτb₀HS⟩,
          ⟨ZFSet.nameVal G' τb₁, nameVal_mem_symSubmodel hτb₁M hτb₁HS⟩])
        (fun r ↦ by fin_cases r <;> rfl)).mpr
        ⟨p, hpG', hMon hp₁G hp₁₂G hp₁₂_1 hp_12 hp₁F⟩) (Subtype.ext h)
    have h3 := (hForcePair_symSubmodel hZF hG' hτfHS hpG' hgpG' (isHS_sockName n i₁ k₂) hτb₀HS
      ((coe_actNameM hZF g _).symm ▸ isHS_actName g hτb₀HS)
      (hMon hp₃G hp₃₄G hp₃₄_3 hp_34 hp₃F) (forcesHS_act_empty hZF g
      ![τfM, sockM0 hZF n i₁ k₂, actNameM hZF g ⟨τb₀, hτb₀M⟩, chkM hZF j₂.1]
      (hMon hp₃G hp₃₄G hp₃₄_3 hp_34 hp₃F) (funext fun r ↦ Subtype.ext <| by
        fin_cases r <;> dsimp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        · exact congrArg Subtype.val hgτf
        · exact (coe_actNameM hZF g _).trans ((actName_sockName g).trans
            (congrArg (sockName n i₁) (DFunLike.congr_fun (swapPerm_ρ_ne hi₁ne) k₂)))
        · rfl
        · exact (coe_actNameM hZF g _).trans (actName_checkName n g _)))).1
    have h2 := (hForcePair_symSubmodel hZF hG' hτfHS hpG' hgpG' (isHS_sockName n i₀ k₁) hτb₁HS
      ((coe_actNameM hZF g _).symm ▸ isHS_actName g hτb₀HS)
      (hMon hp₂G hp₁₂G hp₁₂_2 hp_12 hp₂F) (forcesHS_act_empty hZF g
      ![τfM, sockM0 hZF n i₀ k₁, actNameM hZF g ⟨τb₀, hτb₀M⟩, chkM hZF j₀.1]
      (hMon hp₄G hp₃₄G hp₃₄_4 hp_34 hp₄F)
      (by ext r; fin_cases r <;> simp [hgτf, actNameM_sockM0, actNameM_chkM, g,
        swapPerm_ρ_self]))).1
    exact hNe' (h3.trans h2.symm)

/-- For `1 < n`, $\mathrm{ZF}$ does not prove `weakImpStrongDivisibleSentence n`. -/
theorem not_provable_weakImpStrongDivisible {n : ℕ} (hn : 1 < n) :
    ¬ Theory.Provable zfTheory (weakImpStrongDivisibleSentence n) :=
  not_provable_of_symSubmodel_refutes _ fun {_} hZF hcnt {_} hG hMod ↦
    not_isStronglyDivisibleM_unionName_symSubmodel hn hZF hcnt hG
      ((realize_weakImpStrongDivisibleSentence_iff _ n).mp hMod _ (natM_natZF hZF hG n) _
        (isWeaklyDivisibleM_unionName_symSubmodel hZF hG))

/-- For `1 < n`, $\mathrm{ZF}$ does not prove `strongIffWeakDivisibleSentence n`. -/
theorem not_provable_strongIffWeakDivisible {n : ℕ} (hn : 1 < n) :
    ¬ Theory.Provable zfTheory (strongIffWeakDivisibleSentence n) :=
  not_provable_of_symSubmodel_refutes _ fun {_} hZF hcnt {_} hG hMod ↦
    not_isStronglyDivisibleM_unionName_symSubmodel hn hZF hcnt hG
      (((realize_strongIffWeakDivisibleSentence_iff _ n).mp hMod _ (natM_natZF hZF hG n) _).mpr
        (isWeaklyDivisibleM_unionName_symSubmodel hZF hG))

end Papers.arxiv_2309_11634
