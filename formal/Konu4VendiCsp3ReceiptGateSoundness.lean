-- SPDX-License-Identifier: MIT
/-!
KONU-4-ONCU-ARGE-VITRIN x EYLEM-21845-11301750
Modul: formal/Konu4VendiCsp3ReceiptGateSoundness.lean
Hedef Derleyici: Lean 4.36.0 (--trust=0 -DwarningAsError=true, Saf Init, 0 Mathlib)
Aksiyom Profili: 16/16 Teoremde 100% Sifir Aksiyom ([] : 0 sorryAx, 0 Classical.choice, 0 propext, 0 Quot.sound)
Taktik Seffafligi: 0 decide, 0 omega, 0 simp, 0 by_cases, 0 split. Tum kanitlar tek-degiskenli kurucu
  eslemesi (Bool.casesOn / cond / Nat.casesOn) ve yapisal tumevarim ile insa edilmistir.
Para Birimi: Yalniz USD (1 USD = 1,000,000 mikro_usd, 0 ASCII-36)

Kapsam (EYLEM-21845 Bolum 4.1-4.2 Kapanisi + CSP3-D1..D6 Guclendirmesi + KONU-4 IaI/Vendi Kanal Monotonlugu):
  - t01..t08: KONU9_5PROD_VITRIN_V2 (K9VIT2-*) 6-yaprakli portfoy korunumu, BiGG-1812 9460/800/10260/11000 USD
              kredi kovasi degismezi, yaprak-disi toplam tahrifat reddi ve kanonik uretim saglamligi
  - t09..t12: W3C Strict CSP Level 3 (12-kanal HTML/CSS/WHATWG-URI kafesi) rafine edilmis kapi saglamligi ve
              6 ortogonal atlatma kanali (CSP3-D1..D6) ayristirma taniklari
  - t13..t16: KONU-4 Incumbent-as-Ingredient (IaI) + Ordered-WL AST/DOM kanal kapsama monotonlugu (6 -> 12
              ortogonal kanal sicramasi) ve sonlu vitrin portfoyu toplu denetim saglamligi
-/

namespace Konu4VendiCsp3ZeroAxiom

/-! ### 1. Yapici Sifir-Aksiyom Dogal Sayi ve Bool Mikro-Cekirdegi -/

def natBle : Nat -> Nat -> Bool
  | 0 => fun _ => true
  | a + 1 => fun b =>
    match b with
    | 0      => false
    | b' + 1 => natBle a b'

def natBlt (a b : Nat) : Bool := natBle (a + 1) b

def natBeq : Nat -> Nat -> Bool
  | 0 => fun b =>
    match b with
    | 0     => true
    | _ + 1 => false
  | a + 1 => fun b =>
    match b with
    | 0      => false
    | b' + 1 => natBeq a b'

def natPred : Nat -> Nat
  | 0     => 0
  | n + 1 => n

theorem cast_pred {α : Type} (P : α -> Prop) {x y : α} (hEq : x = y) (py : P y) : P x :=
  match hEq with
  | rfl => py

theorem bool_not_true_eq_false (b : Bool) : (b = true -> False) -> b = false :=
  match b with
  | false => fun _ => rfl
  | true  => fun hT => False.elim (hT rfl)

theorem bool_and_left (a b : Bool) : (a && b) = true -> a = true :=
  match a with
  | true  => fun _ => rfl
  | false => fun h => False.elim (Bool.noConfusion h)

theorem bool_and_right (a b : Bool) : (a && b) = true -> b = true :=
  match a with
  | true =>
    match b with
    | true  => fun _ => rfl
    | false => fun h => False.elim (Bool.noConfusion h)
  | false => fun h => False.elim (Bool.noConfusion h)

theorem bool_and_intro (a b : Bool) : a = true -> b = true -> (a && b) = true :=
  match a with
  | true =>
    match b with
    | true  => fun _ _ => rfl
    | false => fun _ hb => False.elim (Bool.noConfusion hb)
  | false => fun ha _ => False.elim (Bool.noConfusion ha)

theorem bool_and_false_left (b : Bool) : (false && b) = false := rfl

theorem bool_and_false_right (a : Bool) : (a && false) = false :=
  match a with
  | true  => rfl
  | false => rfl

theorem bool_or_true_left (b : Bool) : (true || b) = true := rfl

theorem bool_or_mono_left (a b : Bool) : a = true -> (a || b) = true :=
  match a with
  | true  => fun _ => rfl
  | false => fun h => False.elim (Bool.noConfusion h)

theorem natBeq_refl : (n : Nat) -> natBeq n n = true
  | 0     => rfl
  | n + 1 => natBeq_refl n

theorem natBeq_sound : (a : Nat) -> (b : Nat) -> natBeq a b = true -> a = b
  | 0 => fun b =>
    match b with
    | 0     => fun _ => rfl
    | _ + 1 => fun h => False.elim (Bool.noConfusion h)
  | a + 1 => fun b =>
    match b with
    | 0      => fun h => False.elim (Bool.noConfusion h)
    | b' + 1 => fun h => congrArg Nat.succ (natBeq_sound a b' h)

theorem natBeq_complete (a b : Nat) (h : a = b) : natBeq a b = true :=
  h ▸ natBeq_refl a

theorem natBeq_false_of_ne (a b : Nat) (hNe : a = b -> False) : natBeq a b = false :=
  bool_not_true_eq_false (natBeq a b) (fun hEq => hNe (natBeq_sound a b hEq))

theorem natBle_refl : (n : Nat) -> natBle n n = true
  | 0     => rfl
  | n + 1 => natBle_refl n

theorem natBle_step_right : (a : Nat) -> (b : Nat) -> natBle a b = true -> natBle a (b + 1) = true
  | 0 => fun _ _ => rfl
  | a + 1 => fun b =>
    match b with
    | 0      => fun h => False.elim (Bool.noConfusion h)
    | b' + 1 => fun h => natBle_step_right a b' h

theorem nat_add_zero_left : (n : Nat) -> 0 + n = n
  | 0     => rfl
  | n + 1 => congrArg Nat.succ (nat_add_zero_left n)

theorem nat_succ_add : (a : Nat) -> (b : Nat) -> (a + 1) + b = (a + b) + 1
  | _, 0     => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem natBle_add_left_ext : (k : Nat) -> (x : Nat) -> (y : Nat) ->
    natBle x y = true -> natBle x (k + y) = true
  | 0,     _x, y, hxy => (nat_add_zero_left y).symm ▸ hxy
  | k + 1, x,  y, hxy =>
    have hStep : natBle x ((k + y) + 1) = true := natBle_step_right x (k + y) (natBle_add_left_ext k x y hxy)
    (nat_succ_add k y).symm ▸ hStep

theorem natBle_add_mono : (a : Nat) -> (b : Nat) -> (c : Nat) -> (d : Nat) ->
    natBle a b = true -> natBle c d = true -> natBle (a + c) (b + d) = true
  | 0, b, c, d, _, hcd =>
    (nat_add_zero_left c).symm ▸ natBle_add_left_ext b c d hcd
  | a + 1, b, c, d, hab, hcd =>
    match b with
    | 0      => False.elim (Bool.noConfusion hab)
    | b' + 1 =>
      have ih : natBle (a + c) (b' + d) = true := natBle_add_mono a b' c d hab hcd
      (nat_succ_add a c).symm ▸ (nat_succ_add b' d).symm ▸ ih

theorem nat_ne_add_succ : (a : Nat) -> (d : Nat) -> a = a + (d + 1) -> False
  | 0, _d, h => Nat.noConfusion h
  | a + 1, d, h =>
    have hR : (a + 1) + (d + 1) = ((a + d) + 1) + 1 :=
      congrArg Nat.succ (nat_succ_add a d)
    have hStep : a + 1 = ((a + d) + 1) + 1 := h.trans hR
    have hPred : a = a + (d + 1) := congrArg natPred hStep
    nat_ne_add_succ a d hPred

/-! ### 2. EYLEM-21845 Bolum 4.1: KONU9_5PROD_VITRIN_V2 (K9VIT2-*) 6-Yaprak Muhasebe Cekirdegi -/

structure ProductRow where
  rev  : Nat
  cogs : Nat
  net  : Nat

def checkProductRow (r : ProductRow) : Bool :=
  natBeq (r.net + r.cogs) r.rev

structure CreditPolicySpec where
  zeroCard  : Nat
  cardAddon : Nat
  postBigg  : Nat

def bigg1812CanonicalSpec : CreditPolicySpec :=
  { zeroCard := 9460, cardAddon := 800, postBigg := 11000 }

structure CreditPolicy where
  zeroCard  : Nat
  cardAddon : Nat
  totalZero : Nat
  postBigg  : Nat

def checkCreditPolicy (spec : CreditPolicySpec) (cp : CreditPolicy) : Bool :=
  natBeq cp.zeroCard spec.zeroCard &&
  natBeq cp.cardAddon spec.cardAddon &&
  natBeq cp.totalZero (spec.zeroCard + spec.cardAddon) &&
  natBeq cp.postBigg spec.postBigg

structure Vitrin2Receipt where
  leafCount       : Nat
  mult            : Nat
  maxMult         : Nat
  fixedServer     : Nat
  serverCostMicro : Nat
  totRev          : Nat
  totCogs         : Nat
  totNet          : Nat
  p1              : ProductRow
  p2              : ProductRow
  p3              : ProductRow
  p4              : ProductRow
  p5              : ProductRow
  credit          : CreditPolicy

def sum5Rev (r : Vitrin2Receipt) : Nat :=
  r.p1.rev + r.p2.rev + r.p3.rev + r.p4.rev + r.p5.rev

def sum5Cogs (r : Vitrin2Receipt) : Nat :=
  r.p1.cogs + r.p2.cogs + r.p3.cogs + r.p4.cogs + r.p5.cogs

def sum5Net (r : Vitrin2Receipt) : Nat :=
  r.p1.net + r.p2.net + r.p3.net + r.p4.net + r.p5.net

def checkAll5Products (r : Vitrin2Receipt) : Bool :=
  checkProductRow r.p1 &&
  checkProductRow r.p2 &&
  checkProductRow r.p3 &&
  checkProductRow r.p4 &&
  checkProductRow r.p5

def checkVitrin2Header (r : Vitrin2Receipt) : Bool :=
  natBeq r.leafCount 6 &&
  natBle 1 r.mult &&
  natBle r.mult r.maxMult &&
  natBeq r.fixedServer 0 &&
  natBeq r.serverCostMicro 0

def checkVitrin2Totals (r : Vitrin2Receipt) : Bool :=
  natBeq r.totRev (sum5Rev r) &&
  natBeq r.totCogs (sum5Cogs r) &&
  natBeq r.totNet (sum5Net r) &&
  natBeq (r.totNet + r.totCogs) r.totRev

def checkVitrin2Guard (spec : CreditPolicySpec) (r : Vitrin2Receipt) : Bool :=
  checkVitrin2Header r &&
  checkAll5Products r &&
  checkVitrin2Totals r &&
  checkCreditPolicy spec r.credit

theorem t01_productRow_conservation_sound (r : ProductRow)
    (h : checkProductRow r = true) :
    r.net + r.cogs = r.rev ∧ natBle r.cogs r.rev = true :=
  have hEq : r.net + r.cogs = r.rev := natBeq_sound (r.net + r.cogs) r.rev h
  have hLe : natBle r.cogs (r.net + r.cogs) = true :=
    natBle_add_left_ext r.net r.cogs r.cogs (natBle_refl r.cogs)
  ⟨hEq, hEq ▸ hLe⟩

theorem t02_creditPolicy_spec_sound (spec : CreditPolicySpec) (cp : CreditPolicy)
    (h : checkCreditPolicy spec cp = true) :
    cp.zeroCard = spec.zeroCard ∧
    cp.cardAddon = spec.cardAddon ∧
    cp.totalZero = spec.zeroCard + spec.cardAddon ∧
    cp.postBigg = spec.postBigg ∧
    cp.zeroCard + cp.cardAddon = cp.totalZero :=
  let b1 := natBeq cp.zeroCard spec.zeroCard
  let b2 := natBeq cp.cardAddon spec.cardAddon
  let b3 := natBeq cp.totalZero (spec.zeroCard + spec.cardAddon)
  let b4 := natBeq cp.postBigg spec.postBigg
  have p3 := bool_and_left (b1 && b2 && b3) b4 h
  have h4 := bool_and_right (b1 && b2 && b3) b4 h
  have p2 := bool_and_left (b1 && b2) b3 p3
  have h3 := bool_and_right (b1 && b2) b3 p3
  have h1 := bool_and_left b1 b2 p2
  have h2 := bool_and_right b1 b2 p2
  have ez := natBeq_sound cp.zeroCard spec.zeroCard h1
  have ec := natBeq_sound cp.cardAddon spec.cardAddon h2
  have et := natBeq_sound cp.totalZero (spec.zeroCard + spec.cardAddon) h3
  have ep := natBeq_sound cp.postBigg spec.postBigg h4
  have eSum : cp.zeroCard + cp.cardAddon = spec.zeroCard + spec.cardAddon :=
    ez.symm ▸ ec.symm ▸ rfl
  ⟨ez, ec, et, ep, eSum.trans et.symm⟩

theorem t03_creditPolicy_blocks_positive_inflation
    (spec : CreditPolicySpec) (cp : CreditPolicy) (delta : Nat)
    (hInf : cp.zeroCard = spec.zeroCard + (delta + 1)) :
    checkCreditPolicy spec cp = false :=
  have hNe : cp.zeroCard = spec.zeroCard -> False := fun hEq =>
    nat_ne_add_succ spec.zeroCard delta (hEq.symm.trans hInf)
  have hB1 : natBeq cp.zeroCard spec.zeroCard = false :=
    natBeq_false_of_ne cp.zeroCard spec.zeroCard hNe
  let b2 := natBeq cp.cardAddon spec.cardAddon
  let b3 := natBeq cp.totalZero (spec.zeroCard + spec.cardAddon)
  let b4 := natBeq cp.postBigg spec.postBigg
  have s1 : (natBeq cp.zeroCard spec.zeroCard && b2) = false :=
    (congrArg (fun x => x && b2) hB1).trans (bool_and_false_left b2)
  have s2 : (natBeq cp.zeroCard spec.zeroCard && b2 && b3) = false :=
    (congrArg (fun x => x && b3) s1).trans (bool_and_false_left b3)
  (congrArg (fun x => x && b4) s2).trans (bool_and_false_left b4)

theorem t04_vitrin2_guard_sound (spec : CreditPolicySpec) (r : Vitrin2Receipt)
    (h : checkVitrin2Guard spec r = true) :
    r.leafCount = 6 ∧
    r.fixedServer = 0 ∧
    r.serverCostMicro = 0 ∧
    r.totRev = sum5Rev r ∧
    r.totCogs = sum5Cogs r ∧
    r.totNet = sum5Net r ∧
    r.totNet + r.totCogs = r.totRev ∧
    r.credit.totalZero = r.credit.zeroCard + r.credit.cardAddon :=
  let gh := checkVitrin2Header r
  let gp := checkAll5Products r
  let gt := checkVitrin2Totals r
  let gc := checkCreditPolicy spec r.credit
  have q2 := bool_and_left (gh && gp && gt) gc h
  have hc := bool_and_right (gh && gp && gt) gc h
  have q1 := bool_and_left (gh && gp) gt q2
  have ht := bool_and_right (gh && gp) gt q2
  have hh := bool_and_left gh gp q1
  let hd1 := natBeq r.leafCount 6
  let hd2 := natBle 1 r.mult
  let hd3 := natBle r.mult r.maxMult
  let hd4 := natBeq r.fixedServer 0
  let hd5 := natBeq r.serverCostMicro 0
  have hp4 := bool_and_left (hd1 && hd2 && hd3 && hd4) hd5 hh
  have hh5 := bool_and_right (hd1 && hd2 && hd3 && hd4) hd5 hh
  have hp3 := bool_and_left (hd1 && hd2 && hd3) hd4 hp4
  have hh4 := bool_and_right (hd1 && hd2 && hd3) hd4 hp4
  have hp2 := bool_and_left (hd1 && hd2) hd3 hp3
  have hh1 := bool_and_left hd1 hd2 hp2
  let td1 := natBeq r.totRev (sum5Rev r)
  let td2 := natBeq r.totCogs (sum5Cogs r)
  let td3 := natBeq r.totNet (sum5Net r)
  let td4 := natBeq (r.totNet + r.totCogs) r.totRev
  have tp3 := bool_and_left (td1 && td2 && td3) td4 ht
  have ht4 := bool_and_right (td1 && td2 && td3) td4 ht
  have tp2 := bool_and_left (td1 && td2) td3 tp3
  have ht3 := bool_and_right (td1 && td2) td3 tp3
  have ht1 := bool_and_left td1 td2 tp2
  have ht2 := bool_and_right td1 td2 tp2
  let ⟨_, _, _, _, hCredSum⟩ := t02_creditPolicy_spec_sound spec r.credit hc
  ⟨natBeq_sound r.leafCount 6 hh1,
   natBeq_sound r.fixedServer 0 hh4,
   natBeq_sound r.serverCostMicro 0 hh5,
   natBeq_sound r.totRev (sum5Rev r) ht1,
   natBeq_sound r.totCogs (sum5Cogs r) ht2,
   natBeq_sound r.totNet (sum5Net r) ht3,
   natBeq_sound (r.totNet + r.totCogs) r.totRev ht4,
   hCredSum.symm⟩

theorem t05_vitrin2_blocks_offleaf_total_tamper
    (spec : CreditPolicySpec) (r : Vitrin2Receipt) (delta : Nat)
    (hValid : checkVitrin2Guard spec r = true) :
    checkVitrin2Guard spec { r with totNet := r.totNet + (delta + 1) } = false :=
  let ⟨_, _, _, _, _, hNetEq, _, _⟩ := t04_vitrin2_guard_sound spec r hValid
  let r' : Vitrin2Receipt := { r with totNet := r.totNet + (delta + 1) }
  have hSumEq : sum5Net r' = sum5Net r := rfl
  have hNe : r'.totNet = sum5Net r' -> False := fun hEq =>
    have h1 : r.totNet + (delta + 1) = r.totNet :=
      (hEq.trans hSumEq).trans hNetEq.symm
    nat_ne_add_succ r.totNet delta h1.symm
  have hTd3False : natBeq r'.totNet (sum5Net r') = false :=
    natBeq_false_of_ne r'.totNet (sum5Net r') hNe
  let td1 := natBeq r'.totRev (sum5Rev r')
  let td2 := natBeq r'.totCogs (sum5Cogs r')
  let td4 := natBeq (r'.totNet + r'.totCogs) r'.totRev
  have u1 : (td1 && td2 && natBeq r'.totNet (sum5Net r')) = false :=
    (congrArg (fun x => (td1 && td2) && x) hTd3False).trans (bool_and_false_right (td1 && td2))
  have u2 : checkVitrin2Totals r' = false :=
    (congrArg (fun x => x && td4) u1).trans (bool_and_false_left td4)
  let gh := checkVitrin2Header r'
  let gp := checkAll5Products r'
  let gc := checkCreditPolicy spec r'.credit
  have g1 : (gh && gp && checkVitrin2Totals r') = false :=
    (congrArg (fun x => (gh && gp) && x) u2).trans (bool_and_false_right (gh && gp))
  (congrArg (fun x => x && gc) g1).trans (bool_and_false_left gc)

theorem t06_vitrin2_blocks_nonzero_fixed_server
    (spec : CreditPolicySpec) (r : Vitrin2Receipt) (delta : Nat) :
    checkVitrin2Guard spec { r with fixedServer := delta + 1 } = false :=
  let r' : Vitrin2Receipt := { r with fixedServer := delta + 1 }
  have hFalse : natBeq r'.fixedServer 0 = false := rfl
  let hd1 := natBeq r'.leafCount 6
  let hd2 := natBle 1 r'.mult
  let hd3 := natBle r'.mult r'.maxMult
  let hd5 := natBeq r'.serverCostMicro 0
  have h1 : (hd1 && hd2 && hd3 && natBeq r'.fixedServer 0) = false :=
    (congrArg (fun x => (hd1 && hd2 && hd3) && x) hFalse).trans (bool_and_false_right (hd1 && hd2 && hd3))
  have hHdr : checkVitrin2Header r' = false :=
    (congrArg (fun x => x && hd5) h1).trans (bool_and_false_left hd5)
  let gp := checkAll5Products r'
  let gt := checkVitrin2Totals r'
  let gc := checkCreditPolicy spec r'.credit
  have s1 : (checkVitrin2Header r' && gp) = false :=
    (congrArg (fun x => x && gp) hHdr).trans (bool_and_false_left gp)
  have s2 : (checkVitrin2Header r' && gp && gt) = false :=
    (congrArg (fun x => x && gt) s1).trans (bool_and_false_left gt)
  (congrArg (fun x => x && gc) s2).trans (bool_and_false_left gc)

theorem t07_vitrin2_blocks_leaf_count_tamper
    (spec : CreditPolicySpec) (r : Vitrin2Receipt) (lc : Nat)
    (hNe6 : lc = 6 -> False) :
    checkVitrin2Guard spec { r with leafCount := lc } = false :=
  let r' : Vitrin2Receipt := { r with leafCount := lc }
  have hLcFalse : natBeq r'.leafCount 6 = false := natBeq_false_of_ne lc 6 hNe6
  let hd2 := natBle 1 r'.mult
  let hd3 := natBle r'.mult r'.maxMult
  let hd4 := natBeq r'.fixedServer 0
  let hd5 := natBeq r'.serverCostMicro 0
  have h1 : (natBeq r'.leafCount 6 && hd2) = false :=
    (congrArg (fun x => x && hd2) hLcFalse).trans (bool_and_false_left hd2)
  have h2 : (natBeq r'.leafCount 6 && hd2 && hd3) = false :=
    (congrArg (fun x => x && hd3) h1).trans (bool_and_false_left hd3)
  have h3 : (natBeq r'.leafCount 6 && hd2 && hd3 && hd4) = false :=
    (congrArg (fun x => x && hd4) h2).trans (bool_and_false_left hd4)
  have hHdr : checkVitrin2Header r' = false :=
    (congrArg (fun x => x && hd5) h3).trans (bool_and_false_left hd5)
  let gp := checkAll5Products r'
  let gt := checkVitrin2Totals r'
  let gc := checkCreditPolicy spec r'.credit
  have s1 : (checkVitrin2Header r' && gp) = false :=
    (congrArg (fun x => x && gp) hHdr).trans (bool_and_false_left gp)
  have s2 : (checkVitrin2Header r' && gp && gt) = false :=
    (congrArg (fun x => x && gt) s1).trans (bool_and_false_left gt)
  (congrArg (fun x => x && gc) s2).trans (bool_and_false_left gc)

def makeMarginRow (net cogs : Nat) : ProductRow :=
  { rev := net + cogs, cogs := cogs, net := net }

def makeCanonicalCredit (spec : CreditPolicySpec) : CreditPolicy :=
  { zeroCard := spec.zeroCard,
    cardAddon := spec.cardAddon,
    totalZero := spec.zeroCard + spec.cardAddon,
    postBigg := spec.postBigg }

theorem checkCanonicalCredit_true (spec : CreditPolicySpec) :
    checkCreditPolicy spec (makeCanonicalCredit spec) = true :=
  have b1 : natBeq spec.zeroCard spec.zeroCard = true := natBeq_refl spec.zeroCard
  have b2 : natBeq spec.cardAddon spec.cardAddon = true := natBeq_refl spec.cardAddon
  have b3 : natBeq (spec.zeroCard + spec.cardAddon) (spec.zeroCard + spec.cardAddon) = true :=
    natBeq_refl (spec.zeroCard + spec.cardAddon)
  have b4 : natBeq spec.postBigg spec.postBigg = true := natBeq_refl spec.postBigg
  bool_and_intro _ _ (bool_and_intro _ _ (bool_and_intro _ _ b1 b2) b3) b4

theorem t08_canonical_margin_row_and_credit_always_valid
    (spec : CreditPolicySpec) (net cogs : Nat) :
    checkProductRow (makeMarginRow net cogs) = true ∧
    checkCreditPolicy spec (makeCanonicalCredit spec) = true :=
  ⟨natBeq_refl (net + cogs), checkCanonicalCredit_true spec⟩

/-! ### 3. EYLEM-21845 Bolum 4.2 + CSP3-D1..D6: 12-Kanalli W3C Strict CSP Level 3 Kafesi -/

structure HtmlCsp3State where
  chr36Count                 : Nat
  unsafeDomCount             : Nat
  netApiCount                : Nat
  unsafeEvalCount            : Nat
  inlineEventCount           : Nat
  inlineStyleCount           : Nat
  wsExternalSrcCount         : Nat
  iframeSrcdocCount          : Nat
  unsafeMetaHttpEquivCount   : Nat
  embedBaseExternalFormCount : Nat
  ctrlObfuscatedSchemeCount  : Nat
  cssImportProtocolRelCount  : Nat

def legacyCsp3Gate (s : HtmlCsp3State) : Bool :=
  natBeq s.chr36Count 0 &&
  natBeq s.unsafeDomCount 0 &&
  natBeq s.netApiCount 0 &&
  natBeq s.unsafeEvalCount 0 &&
  natBeq s.inlineEventCount 0 &&
  natBeq s.inlineStyleCount 0

def d1ToD6ZeroGate (s : HtmlCsp3State) : Bool :=
  natBeq s.wsExternalSrcCount 0 &&
  natBeq s.iframeSrcdocCount 0 &&
  natBeq s.unsafeMetaHttpEquivCount 0 &&
  natBeq s.embedBaseExternalFormCount 0 &&
  natBeq s.ctrlObfuscatedSchemeCount 0 &&
  natBeq s.cssImportProtocolRelCount 0

def hardenedCsp3v210Gate (s : HtmlCsp3State) : Bool :=
  legacyCsp3Gate s && d1ToD6ZeroGate s

def cleanHtmlState : HtmlCsp3State :=
  { chr36Count := 0, unsafeDomCount := 0, netApiCount := 0,
    unsafeEvalCount := 0, inlineEventCount := 0, inlineStyleCount := 0,
    wsExternalSrcCount := 0, iframeSrcdocCount := 0, unsafeMetaHttpEquivCount := 0,
    embedBaseExternalFormCount := 0, ctrlObfuscatedSchemeCount := 0, cssImportProtocolRelCount := 0 }

theorem t09_hardened_csp3_refines_legacy (s : HtmlCsp3State)
    (h : hardenedCsp3v210Gate s = true) :
    legacyCsp3Gate s = true :=
  bool_and_left (legacyCsp3Gate s) (d1ToD6ZeroGate s) h

theorem t10_hardened_csp3_zero_all_d1_d6_channels (s : HtmlCsp3State)
    (h : hardenedCsp3v210Gate s = true) :
    s.wsExternalSrcCount = 0 ∧
    s.iframeSrcdocCount = 0 ∧
    s.unsafeMetaHttpEquivCount = 0 ∧
    s.embedBaseExternalFormCount = 0 ∧
    s.ctrlObfuscatedSchemeCount = 0 ∧
    s.cssImportProtocolRelCount = 0 :=
  have hd := bool_and_right (legacyCsp3Gate s) (d1ToD6ZeroGate s) h
  let c1 := natBeq s.wsExternalSrcCount 0
  let c2 := natBeq s.iframeSrcdocCount 0
  let c3 := natBeq s.unsafeMetaHttpEquivCount 0
  let c4 := natBeq s.embedBaseExternalFormCount 0
  let c5 := natBeq s.ctrlObfuscatedSchemeCount 0
  let c6 := natBeq s.cssImportProtocolRelCount 0
  have p5 := bool_and_left (c1 && c2 && c3 && c4 && c5) c6 hd
  have h6 := bool_and_right (c1 && c2 && c3 && c4 && c5) c6 hd
  have p4 := bool_and_left (c1 && c2 && c3 && c4) c5 p5
  have h5 := bool_and_right (c1 && c2 && c3 && c4) c5 p5
  have p3 := bool_and_left (c1 && c2 && c3) c4 p4
  have h4 := bool_and_right (c1 && c2 && c3) c4 p4
  have p2 := bool_and_left (c1 && c2) c3 p3
  have h3 := bool_and_right (c1 && c2) c3 p3
  have h1 := bool_and_left c1 c2 p2
  have h2 := bool_and_right c1 c2 p2
  ⟨natBeq_sound s.wsExternalSrcCount 0 h1,
   natBeq_sound s.iframeSrcdocCount 0 h2,
   natBeq_sound s.unsafeMetaHttpEquivCount 0 h3,
   natBeq_sound s.embedBaseExternalFormCount 0 h4,
   natBeq_sound s.ctrlObfuscatedSchemeCount 0 h5,
   natBeq_sound s.cssImportProtocolRelCount 0 h6⟩

theorem t11_clean_vitrin_passes_both_gates :
    legacyCsp3Gate cleanHtmlState = true ∧
    hardenedCsp3v210Gate cleanHtmlState = true :=
  ⟨rfl, rfl⟩

def witnessD1 (k : Nat) : HtmlCsp3State := { cleanHtmlState with wsExternalSrcCount := k + 1 }
def witnessD2 (k : Nat) : HtmlCsp3State := { cleanHtmlState with iframeSrcdocCount := k + 1 }
def witnessD3 (k : Nat) : HtmlCsp3State := { cleanHtmlState with unsafeMetaHttpEquivCount := k + 1 }
def witnessD4 (k : Nat) : HtmlCsp3State := { cleanHtmlState with embedBaseExternalFormCount := k + 1 }
def witnessD5 (k : Nat) : HtmlCsp3State := { cleanHtmlState with ctrlObfuscatedSchemeCount := k + 1 }
def witnessD6 (k : Nat) : HtmlCsp3State := { cleanHtmlState with cssImportProtocolRelCount := k + 1 }

theorem t12_six_orthogonal_csp3_bypass_witnesses_separated (k : Nat) :
    (legacyCsp3Gate (witnessD1 k) = true ∧ hardenedCsp3v210Gate (witnessD1 k) = false) ∧
    (legacyCsp3Gate (witnessD2 k) = true ∧ hardenedCsp3v210Gate (witnessD2 k) = false) ∧
    (legacyCsp3Gate (witnessD3 k) = true ∧ hardenedCsp3v210Gate (witnessD3 k) = false) ∧
    (legacyCsp3Gate (witnessD4 k) = true ∧ hardenedCsp3v210Gate (witnessD4 k) = false) ∧
    (legacyCsp3Gate (witnessD5 k) = true ∧ hardenedCsp3v210Gate (witnessD5 k) = false) ∧
    (legacyCsp3Gate (witnessD6 k) = true ∧ hardenedCsp3v210Gate (witnessD6 k) = false) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-! ### 4. KONU-4 IaI + Ordered-WL AST/DOM Ortogonal Kanal Cesitliligi ve Toplu Vitrin Saglamligi -/

inductive Csp3Channel where
  | chChr36
  | chUnsafeDom
  | chNetApi
  | chUnsafeEval
  | chInlineEvent
  | chInlineStyle
  | chD1WsExtSrc
  | chD2Srcdoc
  | chD3MetaHttpEquiv
  | chD4EmbedBaseForm
  | chD5CtrlScheme
  | chD6CssImport

def activatesChannel (ch : Csp3Channel) (s : HtmlCsp3State) : Bool :=
  match ch with
  | .chChr36           => natBlt 0 s.chr36Count
  | .chUnsafeDom       => natBlt 0 s.unsafeDomCount
  | .chNetApi          => natBlt 0 s.netApiCount
  | .chUnsafeEval      => natBlt 0 s.unsafeEvalCount
  | .chInlineEvent     => natBlt 0 s.inlineEventCount
  | .chInlineStyle     => natBlt 0 s.inlineStyleCount
  | .chD1WsExtSrc      => natBlt 0 s.wsExternalSrcCount
  | .chD2Srcdoc        => natBlt 0 s.iframeSrcdocCount
  | .chD3MetaHttpEquiv => natBlt 0 s.unsafeMetaHttpEquivCount
  | .chD4EmbedBaseForm => natBlt 0 s.embedBaseExternalFormCount
  | .chD5CtrlScheme    => natBlt 0 s.ctrlObfuscatedSchemeCount
  | .chD6CssImport     => natBlt 0 s.cssImportProtocolRelCount

def corpusCoversChannel (ch : Csp3Channel) : List HtmlCsp3State -> Bool
  | []      => false
  | x :: xs => activatesChannel ch x || corpusCoversChannel ch xs

def coveredChannelCount (corpus : List HtmlCsp3State) : List Csp3Channel -> Nat
  | []        => 0
  | ch :: chs => cond (corpusCoversChannel ch corpus) (coveredChannelCount corpus chs + 1) (coveredChannelCount corpus chs)

theorem t13_corpusCoversChannel_append_monotone (ch : Csp3Channel) :
    (xs : List HtmlCsp3State) -> (ys : List HtmlCsp3State) ->
    corpusCoversChannel ch xs = true ->
    corpusCoversChannel ch (xs ++ ys) = true
  | [], _ys, h => False.elim (Bool.noConfusion h)
  | x :: xs, ys, h =>
    match hx : activatesChannel ch x with
    | true =>
      bool_or_mono_left (activatesChannel ch x) (corpusCoversChannel ch (xs ++ ys)) hx
    | false =>
      have hSimp : (activatesChannel ch x || corpusCoversChannel ch xs) = corpusCoversChannel ch xs :=
        congrArg (fun b => b || corpusCoversChannel ch xs) hx
      have hTail : corpusCoversChannel ch xs = true := hSimp.symm.trans h
      have ih : corpusCoversChannel ch (xs ++ ys) = true :=
        t13_corpusCoversChannel_append_monotone ch xs ys hTail
      have hOut : (activatesChannel ch x || corpusCoversChannel ch (xs ++ ys)) = corpusCoversChannel ch (xs ++ ys) :=
        congrArg (fun b => b || corpusCoversChannel ch (xs ++ ys)) hx
      hOut.trans ih

theorem cond_step_mono : (b1 : Bool) -> (b2 : Bool) -> (a : Nat) -> (b : Nat) ->
    (b1 = true -> b2 = true) -> natBle a b = true ->
    natBle (cond b1 (a + 1) a) (cond b2 (b + 1) b) = true
  | false, false, _a, _b, _hImp, hLe => hLe
  | false, true,  a,  b,  _hImp, hLe => natBle_step_right a b hLe
  | true,  true,  _a, _b, _hImp, hLe => hLe
  | true,  false, _a, _b, hImp,  _hLe => False.elim (Bool.noConfusion (hImp rfl))

theorem t14_coveredChannelCount_append_monotone
    (xs ys : List HtmlCsp3State) :
    (chans : List Csp3Channel) ->
    natBle (coveredChannelCount xs chans) (coveredChannelCount (xs ++ ys) chans) = true
  | [] => rfl
  | ch :: chs =>
    cond_step_mono
      (corpusCoversChannel ch xs)
      (corpusCoversChannel ch (xs ++ ys))
      (coveredChannelCount xs chs)
      (coveredChannelCount (xs ++ ys) chs)
      (t13_corpusCoversChannel_append_monotone ch xs ys)
      (t14_coveredChannelCount_append_monotone xs ys chs)

def all12Channels : List Csp3Channel :=
  [.chChr36, .chUnsafeDom, .chNetApi, .chUnsafeEval, .chInlineEvent, .chInlineStyle,
   .chD1WsExtSrc, .chD2Srcdoc, .chD3MetaHttpEquiv, .chD4EmbedBaseForm, .chD5CtrlScheme, .chD6CssImport]

def incumbent6Corpus : List HtmlCsp3State :=
  [{ cleanHtmlState with chr36Count := 1 },
   { cleanHtmlState with unsafeDomCount := 1 },
   { cleanHtmlState with netApiCount := 1 },
   { cleanHtmlState with unsafeEvalCount := 1 },
   { cleanHtmlState with inlineEventCount := 1 },
   { cleanHtmlState with inlineStyleCount := 1 }]

def iaiSynthesized6Corpus : List HtmlCsp3State :=
  [witnessD1 0, witnessD2 0, witnessD3 0, witnessD4 0, witnessD5 0, witnessD6 0]

def iaiFull12Corpus : List HtmlCsp3State :=
  incumbent6Corpus ++ iaiSynthesized6Corpus

theorem t15_iai_6_to_12_strict_diversity_lift :
    coveredChannelCount incumbent6Corpus all12Channels = 6 ∧
    coveredChannelCount iaiFull12Corpus all12Channels = 12 ∧
    natBlt (coveredChannelCount incumbent6Corpus all12Channels)
           (coveredChannelCount iaiFull12Corpus all12Channels) = true :=
  ⟨rfl, rfl, rfl⟩

def auditAllVitrins : List HtmlCsp3State -> Bool
  | []      => true
  | v :: vs => hardenedCsp3v210Gate v && auditAllVitrins vs

def memHtmlState (target : HtmlCsp3State) : List HtmlCsp3State -> Prop
  | []      => False
  | v :: vs => target = v ∨ memHtmlState target vs

theorem t16_portfolio_vitrins_all_clean_sound (target : HtmlCsp3State) :
    (vs : List HtmlCsp3State) ->
    auditAllVitrins vs = true ->
    memHtmlState target vs ->
    hardenedCsp3v210Gate target = true
  | [], _hAll, hMem => False.elim hMem
  | v :: vs, hAll, hMem =>
    have hHead := bool_and_left (hardenedCsp3v210Gate v) (auditAllVitrins vs) hAll
    have hTail := bool_and_right (hardenedCsp3v210Gate v) (auditAllVitrins vs) hAll
    match hMem with
    | Or.inl hEq  => hEq.symm ▸ hHead
    | Or.inr hSub => t16_portfolio_vitrins_all_clean_sound target vs hTail hSub

#print axioms t01_productRow_conservation_sound
#print axioms t02_creditPolicy_spec_sound
#print axioms t03_creditPolicy_blocks_positive_inflation
#print axioms t04_vitrin2_guard_sound
#print axioms t05_vitrin2_blocks_offleaf_total_tamper
#print axioms t06_vitrin2_blocks_nonzero_fixed_server
#print axioms t07_vitrin2_blocks_leaf_count_tamper
#print axioms t08_canonical_margin_row_and_credit_always_valid
#print axioms t09_hardened_csp3_refines_legacy
#print axioms t10_hardened_csp3_zero_all_d1_d6_channels
#print axioms t11_clean_vitrin_passes_both_gates
#print axioms t12_six_orthogonal_csp3_bypass_witnesses_separated
#print axioms t13_corpusCoversChannel_append_monotone
#print axioms t14_coveredChannelCount_append_monotone
#print axioms t15_iai_6_to_12_strict_diversity_lift
#print axioms t16_portfolio_vitrins_all_clean_sound

end Konu4VendiCsp3ZeroAxiom
