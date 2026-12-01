-- SPDX-License-Identifier: MIT
/-!
# AWS-OSS-NOV30-2026 & EvoMem-VAS v3.2.0 Release Bridge Soundness (Pure-Init Lean 4.36.0)
Work Item : IS-K4-GITHUB-PUBLISH-V32
Topic     : KONU-4-ONCU-ARGE-VITRIN
Builds on : V15-TUR-20261126213938-9DB037 (IS-K4-EVOMEM-VAS-EXACTRAT-EQSAT-V32-20261126)
Zero external imports (Pure Init), zero unproved axioms, zero literal ASCII 36.
-/

set_option autoImplicit false
set_option warningAsError true

/-- Monthly Lock-80 AWS workload schedule in integer USD cents (66.50 USD/month). -/
def awsMonthlyEc2GravitonCents : Int := 2800
def awsMonthlyFargateMcpCents  : Int := 1600
def awsMonthlyS3Pg17CacheCents : Int := 900
def awsMonthlyCloudFrontCents  : Int := 600
def awsMonthlyCodeBuildCents   : Int := 750

def awsMonthlyActiveTotalCents : Int :=
  awsMonthlyEc2GravitonCents + awsMonthlyFargateMcpCents +
  awsMonthlyS3Pg17CacheCents + awsMonthlyCloudFrontCents + awsMonthlyCodeBuildCents

def awsAnnualActiveCapCents    : Int := 12 * awsMonthlyActiveTotalCents
def awsAnnualSafetyReserveCents : Int := 20200
def awsTotalCreditRequestCents  : Int := 100000
def awsLock80HardCeilingCents   : Int := 80000

/-- Non-compensatory release & grant readiness gate in basis points [-30000..9200]. -/
def awsOssNov30V32ReleaseGateBps
    (repoPublic200 ciPyGreen leanZeroSorry kural3OpsecOk budgetLock80Ok : Int)
    (repoCount : Int) (liveV32GateBps : Int) : Int :=
  if repoPublic200 < 0 ∨ repoPublic200 > 1 ∨
     ciPyGreen < 0 ∨ ciPyGreen > 1 ∨
     leanZeroSorry < 0 ∨ leanZeroSorry > 1 ∨
     kural3OpsecOk < 0 ∨ kural3OpsecOk > 1 ∨
     budgetLock80Ok < 0 ∨ budgetLock80Ok > 1 ∨
     repoCount < 0 ∨ repoCount > 20 ∨
     liveV32GateBps < -30000 ∨ liveV32GateBps > 10000 then
    -29000
  else if repoPublic200 ≠ 1 ∨ ciPyGreen ≠ 1 ∨ leanZeroSorry ≠ 1 ∨
          kural3OpsecOk ≠ 1 ∨ budgetLock80Ok ≠ 1 ∨
          repoCount < 5 ∨ liveV32GateBps < 4200 then
    -26000
  else
    let rBonus := (repoCount - 5) * 120
    let gBonus := (liveV32GateBps - 4200) / 4
    5000 + rBonus + gBonus

/-- Symmetric binary squared norm modeling canonicalized math.hypot(a, b)^2 = a^2 + b^2. -/
def hypotSqNorm (a b : Int) : Int := a * a + b * b

theorem thm01_monthly_service_sum_exact_6650_cents :
    awsMonthlyActiveTotalCents = 6650 := by
  decide
#print axioms thm01_monthly_service_sum_exact_6650_cents

theorem thm02_annual_active_79800_within_lock80_80000_ceiling :
    awsAnnualActiveCapCents = 79800 /\
    awsAnnualActiveCapCents <= awsLock80HardCeilingCents /\
    awsLock80HardCeilingCents = awsTotalCreditRequestCents * 4 / 5 := by
  decide
#print axioms thm02_annual_active_79800_within_lock80_80000_ceiling

theorem thm03_active_plus_reserve_reconciles_exact_100000_cents :
    awsAnnualActiveCapCents + awsAnnualSafetyReserveCents = awsTotalCreditRequestCents /\
    awsAnnualSafetyReserveCents >= 20000 := by
  decide
#print axioms thm03_active_plus_reserve_reconciles_exact_100000_cents

theorem thm04_zero_card_overage_under_iam_deny_cap (grossSpendCents : Int)
    (hDeny : grossSpendCents <= awsLock80HardCeilingCents) :
    max 0 (grossSpendCents - awsTotalCreditRequestCents) = 0 := by
  unfold awsLock80HardCeilingCents awsTotalCreditRequestCents at *
  omega
#print axioms thm04_zero_card_overage_under_iam_deny_cap

theorem thm05_http404_or_ci_red_fails_closed_neg26000 :
    awsOssNov30V32ReleaseGateBps 0 1 1 1 1 6 4716 = -26000 /\
    awsOssNov30V32ReleaseGateBps 1 0 1 1 1 6 4716 = -26000 /\
    awsOssNov30V32ReleaseGateBps 1 1 0 1 1 6 4716 = -26000 /\
    awsOssNov30V32ReleaseGateBps 1 1 1 0 1 6 4716 = -26000 /\
    awsOssNov30V32ReleaseGateBps 1 1 1 1 0 6 4716 = -26000 := by
  decide
#print axioms thm05_http404_or_ci_red_fails_closed_neg26000

theorem thm06_live_6repo_v32_4716_witness_exact_5249_bps :
    awsOssNov30V32ReleaseGateBps 1 1 1 1 1 6 4716 = 5249 := by
  decide
#print axioms thm06_live_6repo_v32_4716_witness_exact_5249_bps

theorem thm07_release_gate_separation_gap_at_least_31000_bps :
    awsOssNov30V32ReleaseGateBps 1 1 1 1 1 5 4200 -
      awsOssNov30V32ReleaseGateBps 0 1 1 1 1 6 4716 = 31000 := by
  decide
#print axioms thm07_release_gate_separation_gap_at_least_31000_bps

theorem thm08_symmetric_hypot_commutativity (a b : Int) :
    hypotSqNorm a b = hypotSqNorm b a := by
  unfold hypotSqNorm
  omega
#print axioms thm08_symmetric_hypot_commutativity

theorem thm09_noncommutative_sub_distinguishes_param_swap :
    (50 - 40 : Int) ≠ (40 - 50 : Int) := by
  decide
#print axioms thm09_noncommutative_sub_distinguishes_param_swap

theorem thm10_boundary_anchored_pbt_gap_deterministic (interiorMin : Int)
    (hInt : 4200 <= interiorMin) :
    min 4200 interiorMin - (-26000) = 30200 := by
  omega
#print axioms thm10_boundary_anchored_pbt_gap_deterministic
