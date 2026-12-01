import LowerUnified
import SeedLift
import SeedNumeric7
import SeedNumeric6
import SeedNumeric5
import FastCertifiedFamily7_00
import FastCertifiedFamily7_01
import FastCertifiedFamily6_00
import FastCertifiedFamily6_01
import FastCertifiedFamily5_00
import FastCertifiedFamily5_01
namespace FM06.Lower.C7
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q4234230
abbrev gs := gensFor 4234230 465 4234230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4234230 gs 1 := initial_cover _ _
theorem level2 : Covers 4234230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4234230 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4234230 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4234230 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 4234230 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 4234230 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level4234230 : Covers 4234230 gs 4234230 :=
  enlarge_seeds (n:=47) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 4234230 465 = true := check_of_cover (by decide) level4234230
#print axioms fallback
end Q4234230
namespace Q4201890
abbrev gs := gensFor 4201890 465 4201890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4201890 gs 1 := initial_cover _ _
theorem level2 : Covers 4201890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4201890 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4201890 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4201890 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4201890 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 4201890 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4201890 : Covers 4201890 gs 4201890 :=
  enlarge_seeds (n:=107) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 4201890 465 = true := check_of_cover (by decide) level4201890
#print axioms fallback
end Q4201890
namespace Q4257330
abbrev gs := gensFor 4257330 465 4257330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4257330 gs 1 := initial_cover _ _
theorem level2 : Covers 4257330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4257330 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4257330 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4257330 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4257330 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 4257330 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4257330 : Covers 4257330 gs 4257330 :=
  enlarge_seeds (n:=97) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 4257330 465 = true := check_of_cover (by decide) level4257330
#print axioms fallback
end Q4257330
namespace Q4197270
abbrev gs := gensFor 4197270 465 4197270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4197270 gs 1 := initial_cover _ _
theorem level2 : Covers 4197270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4197270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4197270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4197270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4197270 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 4197270 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4197270 : Covers 4197270 gs 4197270 :=
  enlarge_seeds (n:=79) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 4197270 465 = true := check_of_cover (by decide) level4197270
#print axioms fallback
end Q4197270
namespace Q4253340
abbrev gs := gensFor 4253340 465 4253340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4253340 gs 1 := initial_cover _ _
theorem level4 : Covers 4253340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4253340 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4253340 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4253340 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 4253340 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level103740 : Covers 4253340 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level4253340 : Covers 4253340 gs 4253340 :=
  enlarge_seeds (n:=41) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) step103740
theorem fallback : checkGen 4253340 465 = true := check_of_cover (by decide) level4253340
#print axioms fallback
end Q4253340
namespace Q4205460
abbrev gs := gensFor 4205460 465 4205460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4205460 gs 1 := initial_cover _ _
theorem level4 : Covers 4205460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4205460 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4205460 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4205460 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level7140 : Covers 4205460 gs 7140 :=
  enlarge_seeds (n:=17) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level135660 : Covers 4205460 gs 135660 :=
  enlarge_seeds (n:=19) (ws:=words7140) level7140 ok (by decide) (by decide) (by decide) step7140
theorem level4205460 : Covers 4205460 gs 4205460 :=
  enlarge_seeds (n:=31) (ws:=words135660) level135660 ok (by decide) (by decide) (by decide) step135660
theorem fallback : checkGen 4205460 465 = true := check_of_cover (by decide) level4205460
#print axioms fallback
end Q4205460
namespace Q4229940
abbrev gs := gensFor 4229940 465 4229940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4229940 gs 1 := initial_cover _ _
theorem level4 : Covers 4229940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4229940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4229940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level660 : Covers 4229940 gs 660 :=
  enlarge_seeds (n:=11) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level8580 : Covers 4229940 gs 8580 :=
  enlarge_seeds (n:=13) (ws:=words660) level660 ok (by decide) (by decide) (by decide) step660
theorem level145860 : Covers 4229940 gs 145860 :=
  enlarge_seeds (n:=17) (ws:=words8580) level8580 ok (by decide) (by decide) (by decide) step8580
theorem level4229940 : Covers 4229940 gs 4229940 :=
  enlarge_seeds (n:=29) (ws:=words145860) level145860 ok (by decide) (by decide) (by decide) step145860
theorem fallback : checkGen 4229940 465 = true := check_of_cover (by decide) level4229940
#print axioms fallback
end Q4229940
namespace Q4264260
abbrev gs := gensFor 4264260 466 4264260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4264260 gs 1 := initial_cover _ _
theorem level4 : Covers 4264260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4264260 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4264260 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4264260 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4264260 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 4264260 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4264260 : Covers 4264260 gs 4264260 :=
  enlarge_seeds (n:=71) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 4264260 466 = true := check_of_cover (by decide) level4264260
#print axioms fallback
end Q4264260
namespace Q4280430
abbrev gs := gensFor 4280430 466 4280430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4280430 gs 1 := initial_cover _ _
theorem level2 : Covers 4280430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4280430 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4280430 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4280430 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4280430 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 4280430 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4280430 : Covers 4280430 gs 4280430 :=
  enlarge_seeds (n:=109) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 4280430 466 = true := check_of_cover (by decide) level4280430
#print axioms fallback
end Q4280430
namespace Q4269720
abbrev gs := gensFor 4269720 466 4269720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4269720 gs 1 := initial_cover _ _
theorem level8 : Covers 4269720 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 4269720 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 4269720 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 4269720 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level10920 : Covers 4269720 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level185640 : Covers 4269720 gs 185640 :=
  enlarge_seeds (n:=17) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) step10920
theorem level4269720 : Covers 4269720 gs 4269720 :=
  enlarge_seeds (n:=23) (ws:=words185640) level185640 ok (by decide) (by decide) (by decide) step185640
theorem fallback : checkGen 4269720 466 = true := check_of_cover (by decide) level4269720
#print axioms fallback
end Q4269720
namespace Q4316130
abbrev gs := gensFor 4316130 466 4316130
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4316130 gs 1 := initial_cover _ _
theorem level2 : Covers 4316130 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4316130 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4316130 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4316130 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level8190 : Covers 4316130 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level139230 : Covers 4316130 gs 139230 :=
  enlarge_seeds (n:=17) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) step8190
theorem level4316130 : Covers 4316130 gs 4316130 :=
  enlarge_seeds (n:=31) (ws:=words139230) level139230 ok (by decide) (by decide) (by decide) step139230
theorem fallback : checkGen 4316130 466 = true := check_of_cover (by decide) level4316130
#print axioms fallback
end Q4316130
namespace Q4354350
abbrev gs := gensFor 4354350 467 4354350
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4354350 gs 1 := initial_cover _ _
theorem level2 : Covers 4354350 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4354350 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 4354350 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 4354350 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 4354350 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level150150 : Covers 4354350 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem level4354350 : Covers 4354350 gs 4354350 :=
  enlarge_seeds (n:=29) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) step150150
theorem fallback : checkGen 4354350 467 = true := check_of_cover (by decide) level4354350
#print axioms fallback
end Q4354350
namespace Q4384380
abbrev gs := gensFor 4384380 467 4384380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4384380 gs 1 := initial_cover _ _
theorem level4 : Covers 4384380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4384380 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4384380 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4384380 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4384380 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 4384380 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4384380 : Covers 4384380 gs 4384380 :=
  enlarge_seeds (n:=73) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 4384380 467 = true := check_of_cover (by decide) level4384380
#print axioms fallback
end Q4384380
namespace Q4358970
abbrev gs := gensFor 4358970 467 4358970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4358970 gs 1 := initial_cover _ _
theorem level2 : Covers 4358970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4358970 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4358970 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4358970 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 4358970 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level117810 : Covers 4358970 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level4358970 : Covers 4358970 gs 4358970 :=
  enlarge_seeds (n:=37) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) step117810
theorem fallback : checkGen 4358970 467 = true := check_of_cover (by decide) level4358970
#print axioms fallback
end Q4358970
namespace Q4356660
abbrev gs := gensFor 4356660 467 4356660
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4356660 gs 1 := initial_cover _ _
theorem level4 : Covers 4356660 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4356660 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4356660 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4356660 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4356660 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level106260 : Covers 4356660 gs 106260 :=
  enlarge_seeds (n:=23) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4356660 : Covers 4356660 gs 4356660 :=
  enlarge_seeds (n:=41) (ws:=words106260) level106260 ok (by decide) (by decide) (by decide) step106260
theorem fallback : checkGen 4356660 467 = true := check_of_cover (by decide) level4356660
#print axioms fallback
end Q4356660
namespace Q4362540
abbrev gs := gensFor 4362540 467 4362540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4362540 gs 1 := initial_cover _ _
theorem level4 : Covers 4362540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4362540 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4362540 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4362540 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 4362540 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level92820 : Covers 4362540 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level4362540 : Covers 4362540 gs 4362540 :=
  enlarge_seeds (n:=47) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) step92820
theorem fallback : checkGen 4362540 467 = true := check_of_cover (by decide) level4362540
#print axioms fallback
end Q4362540
namespace Q4444440
abbrev gs := gensFor 4444440 468 4444440
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4444440 gs 1 := initial_cover _ _
theorem level8 : Covers 4444440 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 4444440 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 4444440 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 4444440 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 4444440 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level120120 : Covers 4444440 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level4444440 : Covers 4444440 gs 4444440 :=
  enlarge_seeds (n:=37) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) step120120
theorem fallback : checkGen 4444440 468 = true := check_of_cover (by decide) level4444440
#print axioms fallback
end Q4444440
namespace Q4437510
abbrev gs := gensFor 4437510 468 4437510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4437510 gs 1 := initial_cover _ _
theorem level2 : Covers 4437510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4437510 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4437510 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4437510 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4437510 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 4437510 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4437510 : Covers 4437510 gs 4437510 :=
  enlarge_seeds (n:=113) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 4437510 468 = true := check_of_cover (by decide) level4437510
#print axioms fallback
end Q4437510
namespace Q4432890
abbrev gs := gensFor 4432890 468 4432890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4432890 gs 1 := initial_cover _ _
theorem level2 : Covers 4432890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4432890 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4432890 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4432890 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4432890 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 4432890 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4432890 : Covers 4432890 gs 4432890 :=
  enlarge_seeds (n:=101) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 4432890 468 = true := check_of_cover (by decide) level4432890
#print axioms fallback
end Q4432890
namespace Q4408950
abbrev gs := gensFor 4408950 468 4408950
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4408950 gs 1 := initial_cover _ _
theorem level2 : Covers 4408950 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4408950 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 4408950 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 4408950 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level13650 : Covers 4408950 gs 13650 :=
  enlarge_seeds (n:=13) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level232050 : Covers 4408950 gs 232050 :=
  enlarge_seeds (n:=17) (ws:=words13650) level13650 ok (by decide) (by decide) (by decide) step13650
theorem level4408950 : Covers 4408950 gs 4408950 :=
  enlarge_seeds (n:=19) (ws:=words232050) level232050 ok (by decide) (by decide) (by decide) step232050
theorem fallback : checkGen 4408950 468 = true := check_of_cover (by decide) level4408950
#print axioms fallback
end Q4408950
namespace Q4460820
abbrev gs := gensFor 4460820 468 4460820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4460820 gs 1 := initial_cover _ _
theorem level4 : Covers 4460820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4460820 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4460820 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4460820 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 4460820 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level103740 : Covers 4460820 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level4460820 : Covers 4460820 gs 4460820 :=
  enlarge_seeds (n:=43) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) step103740
theorem fallback : checkGen 4460820 468 = true := check_of_cover (by decide) level4460820
#print axioms fallback
end Q4460820
namespace Q4474470
abbrev gs := gensFor 4474470 469 4474470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4474470 gs 1 := initial_cover _ _
theorem level2 : Covers 4474470 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4474470 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4474470 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4474470 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4474470 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 4474470 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4474470 : Covers 4474470 gs 4474470 :=
  enlarge_seeds (n:=149) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 4474470 469 = true := check_of_cover (by decide) level4474470
#print axioms fallback
end Q4474470
namespace Q4534530
abbrev gs := gensFor 4534530 469 4534530
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4534530 gs 1 := initial_cover _ _
theorem level2 : Covers 4534530 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4534530 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4534530 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4534530 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4534530 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 4534530 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4534530 : Covers 4534530 gs 4534530 :=
  enlarge_seeds (n:=151) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 4534530 469 = true := check_of_cover (by decide) level4534530
#print axioms fallback
end Q4534530
namespace Q4476780
abbrev gs := gensFor 4476780 469 4476780
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4476780 gs 1 := initial_cover _ _
theorem level4 : Covers 4476780 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 4476780 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 4476780 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 4476780 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level13860 : Covers 4476780 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level235620 : Covers 4476780 gs 235620 :=
  enlarge_seeds (n:=17) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) step13860
theorem level4476780 : Covers 4476780 gs 4476780 :=
  enlarge_seeds (n:=19) (ws:=words235620) level235620 ok (by decide) (by decide) (by decide) step235620
theorem fallback : checkGen 4476780 469 = true := check_of_cover (by decide) level4476780
#print axioms fallback
end Q4476780
namespace Q4516050
abbrev gs := gensFor 4516050 469 4516050
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4516050 gs 1 := initial_cover _ _
theorem level2 : Covers 4516050 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4516050 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 4516050 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 4516050 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 4516050 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level196350 : Covers 4516050 gs 196350 :=
  enlarge_seeds (n:=17) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem level4516050 : Covers 4516050 gs 4516050 :=
  enlarge_seeds (n:=23) (ws:=words196350) level196350 ok (by decide) (by decide) (by decide) step196350
theorem fallback : checkGen 4516050 469 = true := check_of_cover (by decide) level4516050
#print axioms fallback
end Q4516050
namespace Q4520670
abbrev gs := gensFor 4520670 469 4520670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4520670 gs 1 := initial_cover _ _
theorem level2 : Covers 4520670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4520670 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4520670 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4520670 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4520670 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 4520670 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4520670 : Covers 4520670 gs 4520670 :=
  enlarge_seeds (n:=103) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 4520670 469 = true := check_of_cover (by decide) level4520670
#print axioms fallback
end Q4520670
namespace Q4512690
abbrev gs := gensFor 4512690 469 4512690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4512690 gs 1 := initial_cover _ _
theorem level2 : Covers 4512690 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4512690 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4512690 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4512690 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level8190 : Covers 4512690 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level155610 : Covers 4512690 gs 155610 :=
  enlarge_seeds (n:=19) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) step8190
theorem level4512690 : Covers 4512690 gs 4512690 :=
  enlarge_seeds (n:=29) (ws:=words155610) level155610 ok (by decide) (by decide) (by decide) step155610
theorem fallback : checkGen 4512690 469 = true := check_of_cover (by decide) level4512690
#print axioms fallback
end Q4512690
namespace Q4594590
abbrev gs := gensFor 4594590 470 4594590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4594590 gs 1 := initial_cover _ _
theorem level2 : Covers 4594590 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 4594590 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 4594590 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level1890 : Covers 4594590 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level20790 : Covers 4594590 gs 20790 :=
  enlarge_seeds (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) step1890
theorem level270270 : Covers 4594590 gs 270270 :=
  enlarge_seeds (n:=13) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) step20790
theorem level4594590 : Covers 4594590 gs 4594590 :=
  enlarge_seeds (n:=17) (ws:=words270270) level270270 ok (by decide) (by decide) (by decide) step270270
theorem fallback : checkGen 4594590 470 = true := check_of_cover (by decide) level4594590
#print axioms fallback
end Q4594590
namespace Q4564560
abbrev gs := gensFor 4564560 470 4564560
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4564560 gs 1 := initial_cover _ _
theorem level16 : Covers 4564560 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 4564560 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 4564560 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 4564560 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level18480 : Covers 4564560 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level240240 : Covers 4564560 gs 240240 :=
  enlarge_seeds (n:=13) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) step18480
theorem level4564560 : Covers 4564560 gs 4564560 :=
  enlarge_seeds (n:=19) (ws:=words240240) level240240 ok (by decide) (by decide) (by decide) step240240
theorem fallback : checkGen 4564560 470 = true := check_of_cover (by decide) level4564560
#print axioms fallback
end Q4564560
namespace Q4555320
abbrev gs := gensFor 4555320 470 4555320
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4555320 gs 1 := initial_cover _ _
theorem level8 : Covers 4555320 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 4555320 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 4555320 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 4555320 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 4555320 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level157080 : Covers 4555320 gs 157080 :=
  enlarge_seeds (n:=17) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level4555320 : Covers 4555320 gs 4555320 :=
  enlarge_seeds (n:=29) (ws:=words157080) level157080 ok (by decide) (by decide) (by decide) step157080
theorem fallback : checkGen 4555320 470 = true := check_of_cover (by decide) level4555320
#print axioms fallback
end Q4555320
namespace Q4622310
abbrev gs := gensFor 4622310 470 4622310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4622310 gs 1 := initial_cover _ _
theorem level2 : Covers 4622310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4622310 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4622310 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4622310 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 4622310 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level159390 : Covers 4622310 gs 159390 :=
  enlarge_seeds (n:=23) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level4622310 : Covers 4622310 gs 4622310 :=
  enlarge_seeds (n:=29) (ws:=words159390) level159390 ok (by decide) (by decide) (by decide) step159390
theorem fallback : checkGen 4622310 470 = true := check_of_cover (by decide) level4622310
#print axioms fallback
end Q4622310
namespace Q4569180
abbrev gs := gensFor 4569180 470 4569180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4569180 gs 1 := initial_cover _ _
theorem level4 : Covers 4569180 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4569180 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4569180 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4569180 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4569180 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level106260 : Covers 4569180 gs 106260 :=
  enlarge_seeds (n:=23) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4569180 : Covers 4569180 gs 4569180 :=
  enlarge_seeds (n:=43) (ws:=words106260) level106260 ok (by decide) (by decide) (by decide) step106260
theorem fallback : checkGen 4569180 470 = true := check_of_cover (by decide) level4569180
#print axioms fallback
end Q4569180
namespace Q4654650
abbrev gs := gensFor 4654650 471 4654650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4654650 gs 1 := initial_cover _ _
theorem level2 : Covers 4654650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4654650 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 4654650 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 4654650 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 4654650 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level150150 : Covers 4654650 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem level4654650 : Covers 4654650 gs 4654650 :=
  enlarge_seeds (n:=31) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) step150150
theorem fallback : checkGen 4654650 471 = true := check_of_cover (by decide) level4654650
#print axioms fallback
end Q4654650
namespace Q4633860
abbrev gs := gensFor 4633860 471 4633860
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4633860 gs 1 := initial_cover _ _
theorem level4 : Covers 4633860 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4633860 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4633860 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4633860 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4633860 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level78540 : Covers 4633860 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4633860 : Covers 4633860 gs 4633860 :=
  enlarge_seeds (n:=59) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) step78540
theorem fallback : checkGen 4633860 471 = true := check_of_cover (by decide) level4633860
#print axioms fallback
end Q4633860
namespace Q4652340
abbrev gs := gensFor 4652340 471 4652340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4652340 gs 1 := initial_cover _ _
theorem level4 : Covers 4652340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4652340 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4652340 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4652340 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4652340 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level87780 : Covers 4652340 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4652340 : Covers 4652340 gs 4652340 :=
  enlarge_seeds (n:=53) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) step87780
theorem fallback : checkGen 4652340 471 = true := check_of_cover (by decide) level4652340
#print axioms fallback
end Q4652340
namespace Q4646460
abbrev gs := gensFor 4646460 471 4646460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4646460 gs 1 := initial_cover _ _
theorem level4 : Covers 4646460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4646460 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4646460 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4646460 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 4646460 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level125580 : Covers 4646460 gs 125580 :=
  enlarge_seeds (n:=23) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level4646460 : Covers 4646460 gs 4646460 :=
  enlarge_seeds (n:=37) (ws:=words125580) level125580 ok (by decide) (by decide) (by decide) step125580
theorem fallback : checkGen 4646460 471 = true := check_of_cover (by decide) level4646460
#print axioms fallback
end Q4646460
namespace Q4680270
abbrev gs := gensFor 4680270 471 4680270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4680270 gs 1 := initial_cover _ _
theorem level2 : Covers 4680270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4680270 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4680270 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4680270 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level10710 : Covers 4680270 gs 10710 :=
  enlarge_seeds (n:=17) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level203490 : Covers 4680270 gs 203490 :=
  enlarge_seeds (n:=19) (ws:=words10710) level10710 ok (by decide) (by decide) (by decide) step10710
theorem level4680270 : Covers 4680270 gs 4680270 :=
  enlarge_seeds (n:=23) (ws:=words203490) level203490 ok (by decide) (by decide) (by decide) step203490
theorem fallback : checkGen 4680270 471 = true := check_of_cover (by decide) level4680270
#print axioms fallback
end Q4680270
namespace Q4774770
abbrev gs := gensFor 4774770 472 4774770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4774770 gs 1 := initial_cover _ _
theorem level2 : Covers 4774770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4774770 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4774770 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4774770 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 4774770 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 4774770 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level4774770 : Covers 4774770 gs 4774770 :=
  enlarge_seeds (n:=53) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 4774770 472 = true := check_of_cover (by decide) level4774770
#print axioms fallback
end Q4774770
namespace Q4744740
abbrev gs := gensFor 4744740 472 4744740
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4744740 gs 1 := initial_cover _ _
theorem level4 : Covers 4744740 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4744740 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4744740 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4744740 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4744740 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 4744740 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4744740 : Covers 4744740 gs 4744740 :=
  enlarge_seeds (n:=79) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 4744740 472 = true := check_of_cover (by decide) level4744740
#print axioms fallback
end Q4744740
namespace Q4714710
abbrev gs := gensFor 4714710 472 4714710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4714710 gs 1 := initial_cover _ _
theorem level2 : Covers 4714710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4714710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4714710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4714710 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4714710 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 4714710 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4714710 : Covers 4714710 gs 4714710 :=
  enlarge_seeds (n:=157) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 4714710 472 = true := check_of_cover (by decide) level4714710
#print axioms fallback
end Q4714710
namespace Q4772040
abbrev gs := gensFor 4772040 472 4772040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4772040 gs 1 := initial_cover _ _
theorem level8 : Covers 4772040 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 4772040 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 4772040 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 4772040 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level10920 : Covers 4772040 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level207480 : Covers 4772040 gs 207480 :=
  enlarge_seeds (n:=19) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) step10920
theorem level4772040 : Covers 4772040 gs 4772040 :=
  enlarge_seeds (n:=23) (ws:=words207480) level207480 ok (by decide) (by decide) (by decide) step207480
theorem fallback : checkGen 4772040 472 = true := check_of_cover (by decide) level4772040
#print axioms fallback
end Q4772040
namespace Q4834830
abbrev gs := gensFor 4834830 473 4834830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4834830 gs 1 := initial_cover _ _
theorem level2 : Covers 4834830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4834830 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4834830 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 4834830 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level16170 : Covers 4834830 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level210210 : Covers 4834830 gs 210210 :=
  enlarge_seeds (n:=13) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) step16170
theorem level4834830 : Covers 4834830 gs 4834830 :=
  enlarge_seeds (n:=23) (ws:=words210210) level210210 ok (by decide) (by decide) (by decide) step210210
theorem fallback : checkGen 4834830 473 = true := check_of_cover (by decide) level4834830
#print axioms fallback
end Q4834830
namespace Q4830210
abbrev gs := gensFor 4830210 473 4830210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4830210 gs 1 := initial_cover _ _
theorem level2 : Covers 4830210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4830210 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4830210 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4830210 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 4830210 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level117810 : Covers 4830210 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level4830210 : Covers 4830210 gs 4830210 :=
  enlarge_seeds (n:=41) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) step117810
theorem fallback : checkGen 4830210 473 = true := check_of_cover (by decide) level4830210
#print axioms fallback
end Q4830210
namespace Q4790940
abbrev gs := gensFor 4790940 473 4790940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4790940 gs 1 := initial_cover _ _
theorem level4 : Covers 4790940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4790940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4790940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4790940 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4790940 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level78540 : Covers 4790940 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4790940 : Covers 4790940 gs 4790940 :=
  enlarge_seeds (n:=61) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) step78540
theorem fallback : checkGen 4790940 473 = true := check_of_cover (by decide) level4790940
#print axioms fallback
end Q4790940
namespace Q4823910
abbrev gs := gensFor 4823910 473 4823910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4823910 gs 1 := initial_cover _ _
theorem level2 : Covers 4823910 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4823910 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4823910 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4823910 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level8190 : Covers 4823910 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level155610 : Covers 4823910 gs 155610 :=
  enlarge_seeds (n:=19) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) step8190
theorem level4823910 : Covers 4823910 gs 4823910 :=
  enlarge_seeds (n:=31) (ws:=words155610) level155610 ok (by decide) (by decide) (by decide) step155610
theorem fallback : checkGen 4823910 473 = true := check_of_cover (by decide) level4823910
#print axioms fallback
end Q4823910
namespace Q4924920
abbrev gs := gensFor 4924920 474 4924920
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4924920 gs 1 := initial_cover _ _
theorem level8 : Covers 4924920 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 4924920 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 4924920 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 4924920 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 4924920 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level120120 : Covers 4924920 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level4924920 : Covers 4924920 gs 4924920 :=
  enlarge_seeds (n:=41) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) step120120
theorem fallback : checkGen 4924920 474 = true := check_of_cover (by decide) level4924920
#print axioms fallback
end Q4924920
namespace Q4894890
abbrev gs := gensFor 4894890 474 4894890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4894890 gs 1 := initial_cover _ _
theorem level2 : Covers 4894890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4894890 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4894890 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4894890 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4894890 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 4894890 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4894890 : Covers 4894890 gs 4894890 :=
  enlarge_seeds (n:=163) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 4894890 474 = true := check_of_cover (by decide) level4894890
#print axioms fallback
end Q4894890
namespace Q4869480
abbrev gs := gensFor 4869480 474 4869480
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4869480 gs 1 := initial_cover _ _
theorem level8 : Covers 4869480 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 4869480 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 4869480 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 4869480 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 4869480 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level157080 : Covers 4869480 gs 157080 :=
  enlarge_seeds (n:=17) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level4869480 : Covers 4869480 gs 4869480 :=
  enlarge_seeds (n:=31) (ws:=words157080) level157080 ok (by decide) (by decide) (by decide) step157080
theorem fallback : checkGen 4869480 474 = true := check_of_cover (by decide) level4869480
#print axioms fallback
end Q4869480
namespace Q4871790
abbrev gs := gensFor 4871790 474 4871790
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4871790 gs 1 := initial_cover _ _
theorem level2 : Covers 4871790 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4871790 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4871790 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4871790 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 4871790 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level131670 : Covers 4871790 gs 131670 :=
  enlarge_seeds (n:=19) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level4871790 : Covers 4871790 gs 4871790 :=
  enlarge_seeds (n:=37) (ws:=words131670) level131670 ok (by decide) (by decide) (by decide) step131670
theorem fallback : checkGen 4871790 474 = true := check_of_cover (by decide) level4871790
#print axioms fallback
end Q4871790
namespace Q4919460
abbrev gs := gensFor 4919460 474 4919460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4919460 gs 1 := initial_cover _ _
theorem level4 : Covers 4919460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4919460 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4919460 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4919460 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 4919460 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level92820 : Covers 4919460 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level4919460 : Covers 4919460 gs 4919460 :=
  enlarge_seeds (n:=53) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) step92820
theorem fallback : checkGen 4919460 474 = true := check_of_cover (by decide) level4919460
#print axioms fallback
end Q4919460
namespace Q4875780
abbrev gs := gensFor 4875780 474 4875780
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4875780 gs 1 := initial_cover _ _
theorem level4 : Covers 4875780 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4875780 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4875780 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4875780 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 4875780 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level103740 : Covers 4875780 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level4875780 : Covers 4875780 gs 4875780 :=
  enlarge_seeds (n:=47) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) step103740
theorem fallback : checkGen 4875780 474 = true := check_of_cover (by decide) level4875780
#print axioms fallback
end Q4875780
namespace Q4984980
abbrev gs := gensFor 4984980 475 4984980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4984980 gs 1 := initial_cover _ _
theorem level4 : Covers 4984980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4984980 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4984980 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4984980 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4984980 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 4984980 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4984980 : Covers 4984980 gs 4984980 :=
  enlarge_seeds (n:=83) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 4984980 475 = true := check_of_cover (by decide) level4984980
#print axioms fallback
end Q4984980
namespace Q4941090
abbrev gs := gensFor 4941090 475 4941090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4941090 gs 1 := initial_cover _ _
theorem level2 : Covers 4941090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4941090 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4941090 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4941090 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 4941090 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level159390 : Covers 4941090 gs 159390 :=
  enlarge_seeds (n:=23) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level4941090 : Covers 4941090 gs 4941090 :=
  enlarge_seeds (n:=31) (ws:=words159390) level159390 ok (by decide) (by decide) (by decide) step159390
theorem fallback : checkGen 4941090 475 = true := check_of_cover (by decide) level4941090
#print axioms fallback
end Q4941090
namespace Q4994220
abbrev gs := gensFor 4994220 475 4994220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4994220 gs 1 := initial_cover _ _
theorem level4 : Covers 4994220 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4994220 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4994220 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4994220 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4994220 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level106260 : Covers 4994220 gs 106260 :=
  enlarge_seeds (n:=23) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4994220 : Covers 4994220 gs 4994220 :=
  enlarge_seeds (n:=47) (ws:=words106260) level106260 ok (by decide) (by decide) (by decide) step106260
theorem fallback : checkGen 4994220 475 = true := check_of_cover (by decide) level4994220
#print axioms fallback
end Q4994220
namespace Q4957260
abbrev gs := gensFor 4957260 475 4957260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4957260 gs 1 := initial_cover _ _
theorem level4 : Covers 4957260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4957260 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4957260 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4957260 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4957260 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level133980 : Covers 4957260 gs 133980 :=
  enlarge_seeds (n:=29) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4957260 : Covers 4957260 gs 4957260 :=
  enlarge_seeds (n:=37) (ws:=words133980) level133980 ok (by decide) (by decide) (by decide) step133980
theorem fallback : checkGen 4957260 475 = true := check_of_cover (by decide) level4957260
#print axioms fallback
end Q4957260
namespace Q5015010
abbrev gs := gensFor 5015010 476 5015010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5015010 gs 1 := initial_cover _ _
theorem level2 : Covers 5015010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 5015010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 5015010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 5015010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 5015010 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 5015010 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level5015010 : Covers 5015010 gs 5015010 :=
  enlarge_seeds (n:=167) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 5015010 476 = true := check_of_cover (by decide) level5015010
#print axioms fallback
end Q5015010
namespace Q5065830
abbrev gs := gensFor 5065830 476 5065830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5065830 gs 1 := initial_cover _ _
theorem level2 : Covers 5065830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 5065830 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 5065830 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 5065830 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 5065830 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level117810 : Covers 5065830 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level5065830 : Covers 5065830 gs 5065830 :=
  enlarge_seeds (n:=43) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) step117810
theorem fallback : checkGen 5065830 476 = true := check_of_cover (by decide) level5065830
#print axioms fallback
end Q5065830
namespace Q5047350
abbrev gs := gensFor 5047350 476 5047350
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5047350 gs 1 := initial_cover _ _
theorem level2 : Covers 5047350 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 5047350 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 5047350 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 5047350 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 5047350 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level219450 : Covers 5047350 gs 219450 :=
  enlarge_seeds (n:=19) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem level5047350 : Covers 5047350 gs 5047350 :=
  enlarge_seeds (n:=23) (ws:=words219450) level219450 ok (by decide) (by decide) (by decide) step219450
theorem fallback : checkGen 5047350 476 = true := check_of_cover (by decide) level5047350
#print axioms fallback
end Q5047350
namespace Q5091240
abbrev gs := gensFor 5091240 476 5091240
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5091240 gs 1 := initial_cover _ _
theorem level8 : Covers 5091240 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 5091240 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 5091240 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 5091240 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 5091240 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level175560 : Covers 5091240 gs 175560 :=
  enlarge_seeds (n:=19) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level5091240 : Covers 5091240 gs 5091240 :=
  enlarge_seeds (n:=29) (ws:=words175560) level175560 ok (by decide) (by decide) (by decide) step175560
theorem fallback : checkGen 5091240 476 = true := check_of_cover (by decide) level5091240
#print axioms fallback
end Q5091240
namespace Q5032170
abbrev gs := gensFor 5032170 476 5032170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5032170 gs 1 := initial_cover _ _
theorem level2 : Covers 5032170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 5032170 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 5032170 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level990 : Covers 5032170 gs 990 :=
  enlarge_seeds (n:=11) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level12870 : Covers 5032170 gs 12870 :=
  enlarge_seeds (n:=13) (ws:=words990) level990 ok (by decide) (by decide) (by decide) step990
theorem level218790 : Covers 5032170 gs 218790 :=
  enlarge_seeds (n:=17) (ws:=words12870) level12870 ok (by decide) (by decide) (by decide) step12870
theorem level5032170 : Covers 5032170 gs 5032170 :=
  enlarge_seeds (n:=23) (ws:=words218790) level218790 ok (by decide) (by decide) (by decide) step218790
theorem fallback : checkGen 5032170 476 = true := check_of_cover (by decide) level5032170
#print axioms fallback
end Q5032170
namespace Q5105100
abbrev gs := gensFor 5105100 477 5105100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5105100 gs 1 := initial_cover _ _
theorem level4 : Covers 5105100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 5105100 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 5105100 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2100 : Covers 5105100 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level23100 : Covers 5105100 gs 23100 :=
  enlarge_seeds (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) step2100
theorem level300300 : Covers 5105100 gs 300300 :=
  enlarge_seeds (n:=13) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) step23100
theorem level5105100 : Covers 5105100 gs 5105100 :=
  enlarge_seeds (n:=17) (ws:=words300300) level300300 ok (by decide) (by decide) (by decide) step300300
theorem fallback : checkGen 5105100 477 = true := check_of_cover (by decide) level5105100
#print axioms fallback
end Q5105100
namespace Q5135130
abbrev gs := gensFor 5135130 477 5135130
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5135130 gs 1 := initial_cover _ _
theorem level2 : Covers 5135130 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 5135130 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 5135130 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level1890 : Covers 5135130 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level20790 : Covers 5135130 gs 20790 :=
  enlarge_seeds (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) step1890
theorem level270270 : Covers 5135130 gs 270270 :=
  enlarge_seeds (n:=13) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) step20790
theorem level5135130 : Covers 5135130 gs 5135130 :=
  enlarge_seeds (n:=19) (ws:=words270270) level270270 ok (by decide) (by decide) (by decide) step270270
theorem fallback : checkGen 5135130 477 = true := check_of_cover (by decide) level5135130
#print axioms fallback
end Q5135130
namespace Q5165160
abbrev gs := gensFor 5165160 477 5165160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5165160 gs 1 := initial_cover _ _
theorem level8 : Covers 5165160 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 5165160 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 5165160 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 5165160 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 5165160 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level120120 : Covers 5165160 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level5165160 : Covers 5165160 gs 5165160 :=
  enlarge_seeds (n:=43) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) step120120
theorem fallback : checkGen 5165160 477 = true := check_of_cover (by decide) level5165160
#print axioms fallback
end Q5165160
namespace Q5151510
abbrev gs := gensFor 5151510 477 5151510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5151510 gs 1 := initial_cover _ _
theorem level2 : Covers 5151510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 5151510 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 5151510 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 5151510 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level8190 : Covers 5151510 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level139230 : Covers 5151510 gs 139230 :=
  enlarge_seeds (n:=17) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) step8190
theorem level5151510 : Covers 5151510 gs 5151510 :=
  enlarge_seeds (n:=37) (ws:=words139230) level139230 ok (by decide) (by decide) (by decide) step139230
theorem fallback : checkGen 5151510 477 = true := check_of_cover (by decide) level5151510
#print axioms fallback
end Q5151510
namespace Q5225220
abbrev gs := gensFor 5225220 478 5225220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5225220 gs 1 := initial_cover _ _
theorem level4 : Covers 5225220 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 5225220 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 5225220 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 5225220 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level13860 : Covers 5225220 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level180180 : Covers 5225220 gs 180180 :=
  enlarge_seeds (n:=13) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) step13860
theorem level5225220 : Covers 5225220 gs 5225220 :=
  enlarge_seeds (n:=29) (ws:=words180180) level180180 ok (by decide) (by decide) (by decide) step180180
theorem fallback : checkGen 5225220 478 = true := check_of_cover (by decide) level5225220
#print axioms fallback
end Q5225220
namespace Q5222910
abbrev gs := gensFor 5222910 478 5222910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5222910 gs 1 := initial_cover _ _
theorem level2 : Covers 5222910 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 5222910 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 5222910 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 5222910 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level16170 : Covers 5222910 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level274890 : Covers 5222910 gs 274890 :=
  enlarge_seeds (n:=17) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) step16170
theorem level5222910 : Covers 5222910 gs 5222910 :=
  enlarge_seeds (n:=19) (ws:=words274890) level274890 ok (by decide) (by decide) (by decide) step274890
theorem fallback : checkGen 5222910 478 = true := check_of_cover (by decide) level5222910
#print axioms fallback
end Q5222910
namespace Q5262180
abbrev gs := gensFor 5262180 478 5262180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5262180 gs 1 := initial_cover _ _
theorem level4 : Covers 5262180 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 5262180 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 5262180 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 5262180 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 5262180 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level78540 : Covers 5262180 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level5262180 : Covers 5262180 gs 5262180 :=
  enlarge_seeds (n:=67) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) step78540
theorem fallback : checkGen 5262180 478 = true := check_of_cover (by decide) level5262180
#print axioms fallback
end Q5262180
namespace Q5179020
abbrev gs := gensFor 5179020 478 5179020
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5179020 gs 1 := initial_cover _ _
theorem level4 : Covers 5179020 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 5179020 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 5179020 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 5179020 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 5179020 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level87780 : Covers 5179020 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level5179020 : Covers 5179020 gs 5179020 :=
  enlarge_seeds (n:=59) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) step87780
theorem fallback : checkGen 5179020 478 = true := check_of_cover (by decide) level5179020
#print axioms fallback
end Q5179020
namespace Q5315310
abbrev gs := gensFor 5315310 479 5315310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5315310 gs 1 := initial_cover _ _
theorem level2 : Covers 5315310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 5315310 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 5315310 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 5315310 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 5315310 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 5315310 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level5315310 : Covers 5315310 gs 5315310 :=
  enlarge_seeds (n:=59) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 5315310 479 = true := check_of_cover (by decide) level5315310
#print axioms fallback
end Q5315310
namespace Q5345340
abbrev gs := gensFor 5345340 479 5345340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5345340 gs 1 := initial_cover _ _
theorem level4 : Covers 5345340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 5345340 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 5345340 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 5345340 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 5345340 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 5345340 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level5345340 : Covers 5345340 gs 5345340 :=
  enlarge_seeds (n:=89) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 5345340 479 = true := check_of_cover (by decide) level5345340
#print axioms fallback
end Q5345340
namespace Q5290740
abbrev gs := gensFor 5290740 479 5290740
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5290740 gs 1 := initial_cover _ _
theorem level4 : Covers 5290740 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 5290740 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 5290740 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 5290740 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level16380 : Covers 5290740 gs 16380 :=
  enlarge_seeds (n:=13) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level278460 : Covers 5290740 gs 278460 :=
  enlarge_seeds (n:=17) (ws:=words16380) level16380 ok (by decide) (by decide) (by decide) step16380
theorem level5290740 : Covers 5290740 gs 5290740 :=
  enlarge_seeds (n:=19) (ws:=words278460) level278460 ok (by decide) (by decide) (by decide) step278460
theorem fallback : checkGen 5290740 479 = true := check_of_cover (by decide) level5290740
#print axioms fallback
end Q5290740
namespace Q5337150
abbrev gs := gensFor 5337150 479 5337150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5337150 gs 1 := initial_cover _ _
theorem level2 : Covers 5337150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 5337150 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 5337150 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 5337150 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level13650 : Covers 5337150 gs 13650 :=
  enlarge_seeds (n:=13) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level232050 : Covers 5337150 gs 232050 :=
  enlarge_seeds (n:=17) (ws:=words13650) level13650 ok (by decide) (by decide) (by decide) step13650
theorem level5337150 : Covers 5337150 gs 5337150 :=
  enlarge_seeds (n:=23) (ws:=words232050) level232050 ok (by decide) (by decide) (by decide) step232050
theorem fallback : checkGen 5337150 479 = true := check_of_cover (by decide) level5337150
#print axioms fallback
end Q5337150
namespace Q5419260
abbrev gs := gensFor 5419260 480 5419260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5419260 gs 1 := initial_cover _ _
theorem level4 : Covers 5419260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 5419260 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 5419260 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 5419260 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level13860 : Covers 5419260 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level235620 : Covers 5419260 gs 235620 :=
  enlarge_seeds (n:=17) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) step13860
theorem level5419260 : Covers 5419260 gs 5419260 :=
  enlarge_seeds (n:=23) (ws:=words235620) level235620 ok (by decide) (by decide) (by decide) step235620
theorem fallback : checkGen 5419260 480 = true := check_of_cover (by decide) level5419260
#print axioms fallback
end Q5419260
namespace Q5398470
abbrev gs := gensFor 5398470 480 5398470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5398470 gs 1 := initial_cover _ _
theorem level2 : Covers 5398470 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 5398470 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 5398470 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 5398470 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 5398470 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level131670 : Covers 5398470 gs 131670 :=
  enlarge_seeds (n:=19) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level5398470 : Covers 5398470 gs 5398470 :=
  enlarge_seeds (n:=41) (ws:=words131670) level131670 ok (by decide) (by decide) (by decide) step131670
theorem fallback : checkGen 5398470 480 = true := check_of_cover (by decide) level5398470
#print axioms fallback
end Q5398470
namespace Q5383560
abbrev gs := gensFor 5383560 480 5383560
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5383560 gs 1 := initial_cover _ _
theorem level8 : Covers 5383560 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 5383560 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 5383560 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 5383560 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level10920 : Covers 5383560 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level185640 : Covers 5383560 gs 185640 :=
  enlarge_seeds (n:=17) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) step10920
theorem level5383560 : Covers 5383560 gs 5383560 :=
  enlarge_seeds (n:=29) (ws:=words185640) level185640 ok (by decide) (by decide) (by decide) step185640
theorem fallback : checkGen 5383560 480 = true := check_of_cover (by decide) level5383560
#print axioms fallback
end Q5383560
namespace Q5525520
abbrev gs := gensFor 5525520 481 5525520
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5525520 gs 1 := initial_cover _ _
theorem level16 : Covers 5525520 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 5525520 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 5525520 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 5525520 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level18480 : Covers 5525520 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level240240 : Covers 5525520 gs 240240 :=
  enlarge_seeds (n:=13) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) step18480
theorem level5525520 : Covers 5525520 gs 5525520 :=
  enlarge_seeds (n:=23) (ws:=words240240) level240240 ok (by decide) (by decide) (by decide) step240240
theorem fallback : checkGen 5525520 481 = true := check_of_cover (by decide) level5525520
#print axioms fallback
end Q5525520
namespace Q5495490
abbrev gs := gensFor 5495490 481 5495490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5495490 gs 1 := initial_cover _ _
theorem level2 : Covers 5495490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 5495490 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 5495490 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 5495490 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 5495490 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 5495490 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level5495490 : Covers 5495490 gs 5495490 :=
  enlarge_seeds (n:=61) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 5495490 481 = true := check_of_cover (by decide) level5495490
#print axioms fallback
end Q5495490
namespace Q5442360
abbrev gs := gensFor 5442360 481 5442360
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5442360 gs 1 := initial_cover _ _
theorem level8 : Covers 5442360 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 5442360 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 5442360 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 5442360 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 5442360 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level175560 : Covers 5442360 gs 175560 :=
  enlarge_seeds (n:=19) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level5442360 : Covers 5442360 gs 5442360 :=
  enlarge_seeds (n:=31) (ws:=words175560) level175560 ok (by decide) (by decide) (by decide) step175560
theorem fallback : checkGen 5442360 481 = true := check_of_cover (by decide) level5442360
#print axioms fallback
end Q5442360
namespace Q5462730
abbrev gs := gensFor 5462730 481 5462730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5462730 gs 1 := initial_cover _ _
theorem level2 : Covers 5462730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 5462730 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 5462730 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 5462730 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level8190 : Covers 5462730 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level188370 : Covers 5462730 gs 188370 :=
  enlarge_seeds (n:=23) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) step8190
theorem level5462730 : Covers 5462730 gs 5462730 :=
  enlarge_seeds (n:=29) (ws:=words188370) level188370 ok (by decide) (by decide) (by decide) step188370
theorem fallback : checkGen 5462730 481 = true := check_of_cover (by decide) level5462730
#print axioms fallback
end Q5462730
namespace Q5585580
abbrev gs := gensFor 5585580 482 5585580
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5585580 gs 1 := initial_cover _ _
theorem level4 : Covers 5585580 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 5585580 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 5585580 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 5585580 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level13860 : Covers 5585580 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level180180 : Covers 5585580 gs 180180 :=
  enlarge_seeds (n:=13) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) step13860
theorem level5585580 : Covers 5585580 gs 5585580 :=
  enlarge_seeds (n:=31) (ws:=words180180) level180180 ok (by decide) (by decide) (by decide) step180180
theorem fallback : checkGen 5585580 482 = true := check_of_cover (by decide) level5585580
#print axioms fallback
end Q5585580
namespace Q5555550
abbrev gs := gensFor 5555550 482 5555550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5555550 gs 1 := initial_cover _ _
theorem level2 : Covers 5555550 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 5555550 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 5555550 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 5555550 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 5555550 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level150150 : Covers 5555550 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem level5555550 : Covers 5555550 gs 5555550 :=
  enlarge_seeds (n:=37) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) step150150
theorem fallback : checkGen 5555550 482 = true := check_of_cover (by decide) level5555550
#print axioms fallback
end Q5555550
namespace Q5537070
abbrev gs := gensFor 5537070 482 5537070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5537070 gs 1 := initial_cover _ _
theorem level2 : Covers 5537070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 5537070 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 5537070 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 5537070 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 5537070 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level117810 : Covers 5537070 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level5537070 : Covers 5537070 gs 5537070 :=
  enlarge_seeds (n:=47) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) step117810
theorem fallback : checkGen 5537070 482 = true := check_of_cover (by decide) level5537070
#print axioms fallback
end Q5537070
namespace Q5542680
abbrev gs := gensFor 5542680 482 5542680
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5542680 gs 1 := initial_cover _ _
theorem level8 : Covers 5542680 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 5542680 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 5542680 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level1320 : Covers 5542680 gs 1320 :=
  enlarge_seeds (n:=11) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level17160 : Covers 5542680 gs 17160 :=
  enlarge_seeds (n:=13) (ws:=words1320) level1320 ok (by decide) (by decide) (by decide) step1320
theorem level291720 : Covers 5542680 gs 291720 :=
  enlarge_seeds (n:=17) (ws:=words17160) level17160 ok (by decide) (by decide) (by decide) step17160
theorem level5542680 : Covers 5542680 gs 5542680 :=
  enlarge_seeds (n:=19) (ws:=words291720) level291720 ok (by decide) (by decide) (by decide) step291720
theorem fallback : checkGen 5542680 482 = true := check_of_cover (by decide) level5542680
#print axioms fallback
end Q5542680
namespace Q5615610
abbrev gs := gensFor 5615610 483 5615610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5615610 gs 1 := initial_cover _ _
theorem level2 : Covers 5615610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 5615610 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 5615610 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 5615610 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level25410 : Covers 5615610 gs 25410 :=
  enlarge_seeds (n:=121) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level330330 : Covers 5615610 gs 330330 :=
  enlarge_seeds (n:=13) (ws:=words25410) level25410 ok (by decide) (by decide) (by decide) step25410
theorem level5615610 : Covers 5615610 gs 5615610 :=
  enlarge_seeds (n:=17) (ws:=words330330) level330330 ok (by decide) (by decide) (by decide) step330330
theorem fallback : checkGen 5615610 483 = true := check_of_cover (by decide) level5615610
#print axioms fallback
end Q5615610
namespace Q5645640
abbrev gs := gensFor 5645640 483 5645640
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5645640 gs 1 := initial_cover _ _
theorem level8 : Covers 5645640 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 5645640 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 5645640 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 5645640 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 5645640 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level120120 : Covers 5645640 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level5645640 : Covers 5645640 gs 5645640 :=
  enlarge_seeds (n:=47) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) step120120
theorem fallback : checkGen 5645640 483 = true := check_of_cover (by decide) level5645640
#print axioms fallback
end Q5645640
namespace Q5694150
abbrev gs := gensFor 5694150 483 5694150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5694150 gs 1 := initial_cover _ _
theorem level2 : Covers 5694150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 5694150 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 5694150 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 5694150 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 5694150 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level196350 : Covers 5694150 gs 196350 :=
  enlarge_seeds (n:=17) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem level5694150 : Covers 5694150 gs 5694150 :=
  enlarge_seeds (n:=29) (ws:=words196350) level196350 ok (by decide) (by decide) (by decide) step196350
theorem fallback : checkGen 5694150 483 = true := check_of_cover (by decide) level5694150
#print axioms fallback
end Q5694150
namespace Q5661810
abbrev gs := gensFor 5661810 483 5661810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5661810 gs 1 := initial_cover _ _
theorem level2 : Covers 5661810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 5661810 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 5661810 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 5661810 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 5661810 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level131670 : Covers 5661810 gs 131670 :=
  enlarge_seeds (n:=19) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level5661810 : Covers 5661810 gs 5661810 :=
  enlarge_seeds (n:=43) (ws:=words131670) level131670 ok (by decide) (by decide) (by decide) step131670
theorem fallback : checkGen 5661810 483 = true := check_of_cover (by decide) level5661810
#print axioms fallback
end Q5661810
namespace Q5705700
abbrev gs := gensFor 5705700 484 5705700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5705700 gs 1 := initial_cover _ _
theorem level4 : Covers 5705700 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 5705700 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 5705700 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level2100 : Covers 5705700 gs 2100 :=
  enlarge_seeds (n:=7) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level23100 : Covers 5705700 gs 23100 :=
  enlarge_seeds (n:=11) (ws:=words2100) level2100 ok (by decide) (by decide) (by decide) step2100
theorem level300300 : Covers 5705700 gs 300300 :=
  enlarge_seeds (n:=13) (ws:=words23100) level23100 ok (by decide) (by decide) (by decide) step23100
theorem level5705700 : Covers 5705700 gs 5705700 :=
  enlarge_seeds (n:=19) (ws:=words300300) level300300 ok (by decide) (by decide) (by decide) step300300
theorem fallback : checkGen 5705700 484 = true := check_of_cover (by decide) level5705700
#print axioms fallback
end Q5705700
namespace Q5754840
abbrev gs := gensFor 5754840 484 5754840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5754840 gs 1 := initial_cover _ _
theorem level8 : Covers 5754840 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 5754840 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 5754840 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 5754840 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level10920 : Covers 5754840 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level185640 : Covers 5754840 gs 185640 :=
  enlarge_seeds (n:=17) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) step10920
theorem level5754840 : Covers 5754840 gs 5754840 :=
  enlarge_seeds (n:=31) (ws:=words185640) level185640 ok (by decide) (by decide) (by decide) step185640
theorem fallback : checkGen 5754840 484 = true := check_of_cover (by decide) level5754840
#print axioms fallback
end Q5754840
namespace Q5825820
abbrev gs := gensFor 5825820 485 5825820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5825820 gs 1 := initial_cover _ _
theorem level4 : Covers 5825820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 5825820 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 5825820 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 5825820 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 5825820 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 5825820 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level5825820 : Covers 5825820 gs 5825820 :=
  enlarge_seeds (n:=97) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 5825820 485 = true := check_of_cover (by decide) level5825820
#print axioms fallback
end Q5825820
namespace Q5811960
abbrev gs := gensFor 5811960 485 5811960
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5811960 gs 1 := initial_cover _ _
theorem level8 : Covers 5811960 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 5811960 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 5811960 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 5811960 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 5811960 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level157080 : Covers 5811960 gs 157080 :=
  enlarge_seeds (n:=17) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level5811960 : Covers 5811960 gs 5811960 :=
  enlarge_seeds (n:=37) (ws:=words157080) level157080 ok (by decide) (by decide) (by decide) step157080
theorem fallback : checkGen 5811960 485 = true := check_of_cover (by decide) level5811960
#print axioms fallback
end Q5811960
namespace Q5969040
abbrev gs := gensFor 5969040 486 5969040
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5969040 gs 1 := initial_cover _ _
theorem level16 : Covers 5969040 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 5969040 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 5969040 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 5969040 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level18480 : Covers 5969040 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level314160 : Covers 5969040 gs 314160 :=
  enlarge_seeds (n:=17) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) step18480
theorem level5969040 : Covers 5969040 gs 5969040 :=
  enlarge_seeds (n:=19) (ws:=words314160) level314160 ok (by decide) (by decide) (by decide) step314160
theorem fallback : checkGen 5969040 486 = true := check_of_cover (by decide) level5969040
#print axioms fallback
end Q5969040
namespace Q5965050
abbrev gs := gensFor 5965050 486 5965050
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 5965050 gs 1 := initial_cover _ _
theorem level2 : Covers 5965050 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 5965050 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 5965050 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 5965050 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level13650 : Covers 5965050 gs 13650 :=
  enlarge_seeds (n:=13) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level259350 : Covers 5965050 gs 259350 :=
  enlarge_seeds (n:=19) (ws:=words13650) level13650 ok (by decide) (by decide) (by decide) step13650
theorem level5965050 : Covers 5965050 gs 5965050 :=
  enlarge_seeds (n:=23) (ws:=words259350) level259350 ok (by decide) (by decide) (by decide) step259350
theorem fallback : checkGen 5965050 486 = true := check_of_cover (by decide) level5965050
#print axioms fallback
end Q5965050
namespace Q6036030
abbrev gs := gensFor 6036030 487 6036030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 6036030 gs 1 := initial_cover _ _
theorem level2 : Covers 6036030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 6036030 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 6036030 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 6036030 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 6036030 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 6036030 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level6036030 : Covers 6036030 gs 6036030 :=
  enlarge_seeds (n:=67) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 6036030 487 = true := check_of_cover (by decide) level6036030
#print axioms fallback
end Q6036030
namespace Q6056820
abbrev gs := gensFor 6056820 487 6056820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 6056820 gs 1 := initial_cover _ _
theorem level4 : Covers 6056820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 6056820 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 6056820 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 6056820 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level13860 : Covers 6056820 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level263340 : Covers 6056820 gs 263340 :=
  enlarge_seeds (n:=19) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) step13860
theorem level6056820 : Covers 6056820 gs 6056820 :=
  enlarge_seeds (n:=23) (ws:=words263340) level263340 ok (by decide) (by decide) (by decide) step263340
theorem fallback : checkGen 6056820 487 = true := check_of_cover (by decide) level6056820
#print axioms fallback
end Q6056820
namespace Q6016920
abbrev gs := gensFor 6016920 487 6016920
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 6016920 gs 1 := initial_cover _ _
theorem level8 : Covers 6016920 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 6016920 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 6016920 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 6016920 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level10920 : Covers 6016920 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level207480 : Covers 6016920 gs 207480 :=
  enlarge_seeds (n:=19) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) step10920
theorem level6016920 : Covers 6016920 gs 6016920 :=
  enlarge_seeds (n:=29) (ws:=words207480) level207480 ok (by decide) (by decide) (by decide) step207480
theorem fallback : checkGen 6016920 487 = true := check_of_cover (by decide) level6016920
#print axioms fallback
end Q6016920
namespace Q6126120
abbrev gs := gensFor 6126120 488 6126120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 6126120 gs 1 := initial_cover _ _
theorem level8 : Covers 6126120 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 6126120 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 6126120 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level2520 : Covers 6126120 gs 2520 :=
  enlarge_seeds (n:=7) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level27720 : Covers 6126120 gs 27720 :=
  enlarge_seeds (n:=11) (ws:=words2520) level2520 ok (by decide) (by decide) (by decide) step2520
theorem level360360 : Covers 6126120 gs 360360 :=
  enlarge_seeds (n:=13) (ws:=words27720) level27720 ok (by decide) (by decide) (by decide) step27720
theorem level6126120 : Covers 6126120 gs 6126120 :=
  enlarge_seeds (n:=17) (ws:=words360360) level360360 ok (by decide) (by decide) (by decide) step360360
theorem fallback : checkGen 6126120 488 = true := check_of_cover (by decide) level6126120
#print axioms fallback
end Q6126120
namespace Q6096090
abbrev gs := gensFor 6096090 488 6096090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 6096090 gs 1 := initial_cover _ _
theorem level2 : Covers 6096090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 6096090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 6096090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 6096090 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level16170 : Covers 6096090 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level210210 : Covers 6096090 gs 210210 :=
  enlarge_seeds (n:=13) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) step16170
theorem level6096090 : Covers 6096090 gs 6096090 :=
  enlarge_seeds (n:=29) (ws:=words210210) level210210 ok (by decide) (by decide) (by decide) step210210
theorem fallback : checkGen 6096090 488 = true := check_of_cover (by decide) level6096090
#print axioms fallback
end Q6096090
namespace Q6156150
abbrev gs := gensFor 6156150 488 6156150
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 6156150 gs 1 := initial_cover _ _
theorem level2 : Covers 6156150 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 6156150 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 6156150 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 6156150 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 6156150 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level150150 : Covers 6156150 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem level6156150 : Covers 6156150 gs 6156150 :=
  enlarge_seeds (n:=41) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) step150150
theorem fallback : checkGen 6156150 488 = true := check_of_cover (by decide) level6156150
#print axioms fallback
end Q6156150
namespace Q6086850
abbrev gs := gensFor 6086850 488 6086850
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 6086850 gs 1 := initial_cover _ _
theorem level2 : Covers 6086850 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 6086850 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 6086850 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 6086850 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 6086850 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level196350 : Covers 6086850 gs 196350 :=
  enlarge_seeds (n:=17) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem level6086850 : Covers 6086850 gs 6086850 :=
  enlarge_seeds (n:=31) (ws:=words196350) level196350 ok (by decide) (by decide) (by decide) step196350
theorem fallback : checkGen 6086850 488 = true := check_of_cover (by decide) level6086850
#print axioms fallback
end Q6086850
namespace Q6163080
abbrev gs := gensFor 6163080 488 6163080
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 6163080 gs 1 := initial_cover _ _
theorem level8 : Covers 6163080 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 6163080 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 6163080 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 6163080 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 6163080 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level212520 : Covers 6163080 gs 212520 :=
  enlarge_seeds (n:=23) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level6163080 : Covers 6163080 gs 6163080 :=
  enlarge_seeds (n:=29) (ws:=words212520) level212520 ok (by decide) (by decide) (by decide) step212520
theorem fallback : checkGen 6163080 488 = true := check_of_cover (by decide) level6163080
#print axioms fallback
end Q6163080
namespace Q6172530
abbrev gs := gensFor 6172530 488 6172530
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 6172530 gs 1 := initial_cover _ _
theorem level2 : Covers 6172530 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 6172530 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 6172530 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 6172530 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level19110 : Covers 6172530 gs 19110 :=
  enlarge_seeds (n:=13) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level324870 : Covers 6172530 gs 324870 :=
  enlarge_seeds (n:=17) (ws:=words19110) level19110 ok (by decide) (by decide) (by decide) step19110
theorem level6172530 : Covers 6172530 gs 6172530 :=
  enlarge_seeds (n:=19) (ws:=words324870) level324870 ok (by decide) (by decide) (by decide) step324870
theorem fallback : checkGen 6172530 488 = true := check_of_cover (by decide) level6172530
#print axioms fallback
end Q6172530
namespace Q6276270
abbrev gs := gensFor 6276270 489 6276270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 6276270 gs 1 := initial_cover _ _
theorem level2 : Covers 6276270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 6276270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 6276270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 6276270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level25410 : Covers 6276270 gs 25410 :=
  enlarge_seeds (n:=121) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level330330 : Covers 6276270 gs 330330 :=
  enlarge_seeds (n:=13) (ws:=words25410) level25410 ok (by decide) (by decide) (by decide) step25410
theorem level6276270 : Covers 6276270 gs 6276270 :=
  enlarge_seeds (n:=19) (ws:=words330330) level330330 ok (by decide) (by decide) (by decide) step330330
theorem fallback : checkGen 6276270 489 = true := check_of_cover (by decide) level6276270
#print axioms fallback
end Q6276270
namespace Q6216210
abbrev gs := gensFor 6216210 489 6216210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 6216210 gs 1 := initial_cover _ _
theorem level2 : Covers 6216210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 6216210 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 6216210 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level1890 : Covers 6216210 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level20790 : Covers 6216210 gs 20790 :=
  enlarge_seeds (n:=11) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) step1890
theorem level270270 : Covers 6216210 gs 270270 :=
  enlarge_seeds (n:=13) (ws:=words20790) level20790 ok (by decide) (by decide) (by decide) step20790
theorem level6216210 : Covers 6216210 gs 6216210 :=
  enlarge_seeds (n:=23) (ws:=words270270) level270270 ok (by decide) (by decide) (by decide) step270270
theorem fallback : checkGen 6216210 489 = true := check_of_cover (by decide) level6216210
#print axioms fallback
end Q6216210
end FM06.Lower.C7
namespace FM06.LowerSum7_465
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 465 = (2511650893339354530626267304202092676736841295732183270693032761069965504106335096650514113374304704176899659787916935748841191779611597254382423514955824911625064526189110304745318059634735430029366152810713/549809016835540055074419465654437634392721292518548424951198811087355923280337684971361270963535293508004636250502768484467040807917290441578117333561441391121384226835042471145651969612292046240000000000000 : Rat) := by
  rw [ces_terms_cap 465 700 (by decide), primes_eq, entries_eq]
  exact s_0_466
end FM06.LowerSum7_465
namespace FM06.Lower.C7.N465
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 465 = base := by
  unfold coreData; simp only [show 465<NP by decide,ite_true,FM06.LowerSum7_465.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4194304≤q) (hi : q<4260320) :
    sumDiv q (wList anchor) 0 ≤ 1170072072313 ∨ Ankeny.Checker.checkGen q 465=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1170072072313) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4234230.fallback
    · exact Q4201890.fallback
    · exact Q4257330.fallback
    · exact Q4197270.fallback
    · exact Q4234230.fallback
    · exact Q4197270.fallback
    · exact Q4257330.fallback
    · exact Q4253340.fallback
    · exact Q4253340.fallback
    · exact Q4234230.fallback
    · exact Q4205460.fallback
    · exact Q4205460.fallback
    · exact Q4205460.fallback
    · exact Q4253340.fallback
    · exact Q4229940.fallback
    · exact Q4229940.fallback
    · exact Q4234230.fallback
    · exact Q4229940.fallback
    · exact Q4229940.fallback
    · exact Q4205460.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N465
namespace FM06.LowerSum7_466
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 466 = (623185613748637355346233285830521746024010973714740469549904962937989494258116069008453259592955920260166679115904883441335163198467526002871664411700676737145852808529718268273862511235578592387680632759576899/136352636175213933658456027482300533329394880544600009387897305149664268973523745872897595198956752789985149790124686584147826120363488029511373098723237464998103288255090532844121688463848427467520000000000000 : Rat) := by
  rw [ces_terms_cap 466 700 (by decide), primes_eq, entries_eq]
  exact s_0_467
end FM06.LowerSum7_466
namespace FM06.Lower.C7.N466
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 466 = base := by
  unfold coreData; simp only [show 466<NP by decide,ite_true,FM06.LowerSum7_466.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4260320≤q) (hi : q<4331593) :
    sumDiv q (wList anchor) 0 ≤ 1172165898347 ∨ Ankeny.Checker.checkGen q 466=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1172165898347) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4264260.fallback
    · exact Q4280430.fallback
    · exact Q4264260.fallback
    · exact Q4269720.fallback
    · exact Q4316130.fallback
    · exact Q4269720.fallback
    · exact Q4316130.fallback
    · exact Q4264260.fallback
    · exact Q4269720.fallback
    · exact Q4316130.fallback
    · exact Q4269720.fallback
    · exact Q4316130.fallback
    · exact Q4269720.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N466
namespace FM06.LowerSum7_467
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 467 = (72791352748458912677717069218365234953271422319575685711047721862904446678755403242535287596577524799198819042320192584192001466236731209825252537990081247552833094097392306422002445458620389578582961247448561677/15919170273456226754624741208558587266206852303582051096037010376223303402658897330660794239478200888230766237997057158699258699552437227445452809275937974038528558903781819709551207128154303906832960000000000000 : Rat) := by
  rw [ces_terms_cap 467 700 (by decide), primes_eq, entries_eq]
  exact s_0_468
end FM06.LowerSum7_467
namespace FM06.Lower.C7.N467
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 467 = base := by
  unfold coreData; simp only [show 467<NP by decide,ite_true,FM06.LowerSum7_467.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4331593≤q) (hi : q<4404061) :
    sumDiv q (wList anchor) 0 ≤ 1174128555272 ∨ Ankeny.Checker.checkGen q 467=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1174128555272) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4354350.fallback
    · exact Q4384380.fallback
    · exact Q4358970.fallback
    · exact Q4356660.fallback
    · exact Q4354350.fallback
    · exact Q4358970.fallback
    · exact Q4356660.fallback
    · exact Q4384380.fallback
    · exact Q4362540.fallback
    · exact Q4354350.fallback
    · exact Q4362540.fallback
    · exact Q4384380.fallback
    · exact Q4358970.fallback
    · exact Q4362540.fallback
    · exact Q4356660.fallback
    · exact Q4354350.fallback
    · exact Q4358970.fallback
    · exact Q4354350.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N467
namespace FM06.LowerSum7_468
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 468 = (582608685011153935286387357618168167618591779141282555036161971642316517882454429412717711039775048284267761836467453723842592890716246672965539580928043140985894282264850573178620976989871017984174334453967307291/127353362187649814036997929668468698129654818428656408768296083009786427221271178645286353915825607105846129903976457269594069596419497819563622474207503792308228471230254557676409657025234431254663680000000000000 : Rat) := by
  rw [ces_terms_cap 468 700 (by decide), primes_eq, entries_eq]
  exact s_0_469
end FM06.LowerSum7_468
namespace FM06.Lower.C7.N468
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 468 = base := by
  unfold coreData; simp only [show 468<NP by decide,ite_true,FM06.LowerSum7_468.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4404061≤q) (hi : q<4473374) :
    sumDiv q (wList anchor) 0 ≤ 1176311278566 ∨ Ankeny.Checker.checkGen q 468=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1176311278566) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4444440.fallback
    · exact Q4437510.fallback
    · exact Q4432890.fallback
    · exact Q4444440.fallback
    · exact Q4408950.fallback
    · exact Q4460820.fallback
    · exact Q4444440.fallback
    · exact Q4460820.fallback
    · exact Q4408950.fallback
    · exact Q4460820.fallback
    · exact Q4444440.fallback
    · exact Q4408950.fallback
    · exact Q4444440.fallback
    · exact Q4408950.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N468
namespace FM06.LowerSum7_469
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 469 = (2276895949678484688700256497624540970695461349699374581034892362218460553922467679039445154854209526121633771462097691156177950658398679754036193745150126924851850751699447625454658334131075904247744818000779361/497474071045507086082023162767455852068964134486939096751156574256978231333090541583149819983693777757211444937408036209351834361013663357670400289873061688704017465743181865923475222754821997088530000000000000 : Rat) := by
  rw [ces_terms_cap 469 700 (by decide), primes_eq, entries_eq]
  exact s_0_470
end FM06.LowerSum7_469
namespace FM06.Lower.C7.N469
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 469 = base := by
  unfold coreData; simp only [show 469<NP by decide,ite_true,FM06.LowerSum7_469.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4473374≤q) (hi : q<4548213) :
    sumDiv q (wList anchor) 0 ≤ 1178398783010 ∨ Ankeny.Checker.checkGen q 469=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1178398783010) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4474470.fallback
    · exact Q4534530.fallback
    · exact Q4476780.fallback
    · exact Q4516050.fallback
    · exact Q4520670.fallback
    · exact Q4516050.fallback
    · exact Q4512690.fallback
    · exact Q4512690.fallback
    · exact Q4516050.fallback
    · exact Q4512690.fallback
    · exact Q4476780.fallback
    · exact Q4516050.fallback
    · exact Q4512690.fallback
    · exact Q4476780.fallback
    · exact Q4516050.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N469
namespace FM06.LowerSum7_470
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 470 = (13704280300958756480709295444814153588282939517124559181891141521309518276165282293361599868910845124574918086709191301959618273142237736451466530388054274411471334660206744557879078961348367915930443956621722329301/2992804011409770629869451347209014406046888233073425606054957950729981039699872698164229317021901766987384052743446745835460635515858198759745128143876339119243369073910982105395626940093009134484596480000000000000 : Rat) := by
  rw [ces_terms_cap 470 700 (by decide), primes_eq, entries_eq]
  exact s_0_471
end FM06.LowerSum7_470
namespace FM06.Lower.C7.N470
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 470 = base := by
  unfold coreData; simp only [show 470<NP by decide,ite_true,FM06.LowerSum7_470.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4548213≤q) (hi : q<4624304) :
    sumDiv q (wList anchor) 0 ≤ 1180390865875 ∨ Ankeny.Checker.checkGen q 470=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1180390865875) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4594590.fallback
    · exact Q4564560.fallback
    · exact Q4555320.fallback
    · exact Q4622310.fallback
    · exact Q4569180.fallback
    · exact Q4569180.fallback
    · exact Q4594590.fallback
    · exact Q4555320.fallback
    · exact Q4622310.fallback
    · exact Q4569180.fallback
    · exact Q4594590.fallback
    · exact Q4564560.fallback
    · exact Q4555320.fallback
    · exact Q4622310.fallback
    · exact Q4594590.fallback
    · exact Q4564560.fallback
    · exact Q4555320.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N470
namespace FM06.LowerSum7_471
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 471 = (72929399346112705298371608721277403510015315603682764750072278204613450928997911974063707984081208184376031404337143016828392106645310608298848102363181034329469420848255653559600599847351703627817548948095360927/15919170273456226754624741208558587266206852303582051096037010376223303402658897330660794239478200888230766237997057158699258699552437227445452809275937974038528558903781819709551207128154303906832960000000000000 : Rat) := by
  rw [ces_terms_cap 471 700 (by decide), primes_eq, entries_eq]
  exact s_0_472
end FM06.LowerSum7_471
namespace FM06.Lower.C7.N471
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 471 = base := by
  unfold coreData; simp only [show 471<NP by decide,ite_true,FM06.LowerSum7_471.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4624304≤q) (hi : q<4701669) :
    sumDiv q (wList anchor) 0 ≤ 1182469581280 ∨ Ankeny.Checker.checkGen q 471=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1182469581280) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4654650.fallback
    · exact Q4633860.fallback
    · exact Q4652340.fallback
    · exact Q4654650.fallback
    · exact Q4652340.fallback
    · exact Q4633860.fallback
    · exact Q4646460.fallback
    · exact Q4654650.fallback
    · exact Q4646460.fallback
    · exact Q4680270.fallback
    · exact Q4680270.fallback
    · exact Q4633860.fallback
    · exact Q4680270.fallback
    · exact Q4652340.fallback
    · exact Q4646460.fallback
    · exact Q4654650.fallback
    · exact Q4680270.fallback
    · exact Q4654650.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N471
namespace FM06.LowerSum7_472
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 472 = (1167416726496314480992976840793489157143290796808737845418312958151595765583146689700475025380589332143895809020766456506891514630653839047079613100202740620667181619950507262998171784841843560256882075171238107457/254706724375299628073995859336937396259309636857312817536592166019572854442542357290572707831651214211692259807952914539188139192838995639127244948415007584616456942460509115352819314050468862509327360000000000000 : Rat) := by
  rw [ces_terms_cap 472 700 (by decide), primes_eq, entries_eq]
  exact s_0_473
end FM06.LowerSum7_472
namespace FM06.Lower.C7.N472
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 472 = base := by
  unfold coreData; simp only [show 472<NP by decide,ite_true,FM06.LowerSum7_472.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4701669≤q) (hi : q<4780327) :
    sumDiv q (wList anchor) 0 ≤ 1184452756756 ∨ Ankeny.Checker.checkGen q 472=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1184452756756) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4774770.fallback
    · exact Q4744740.fallback
    · exact Q4714710.fallback
    · exact Q4774770.fallback
    · exact Q4744740.fallback
    · exact Q4772040.fallback
    · exact Q4774770.fallback
    · exact Q4772040.fallback
    · exact Q4772040.fallback
    · exact Q4772040.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N472
namespace FM06.LowerSum7_473
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 473 = (36498773542561807804495355073038269786719813279472463723463447670794095963898137581970422872042834610622348774611444580317575772704688379776891878117234069186240611371618938361860732323008581021621540042864834401/7959585136728113377312370604279293633103426151791025548018505188111651701329448665330397119739100444115383118998528579349629349776218613722726404637968987019264279451890909854775603564077151953416480000000000000 : Rat) := by
  rw [ces_terms_cap 473 700 (by decide), primes_eq, entries_eq]
  exact s_0_474
end FM06.LowerSum7_473
namespace FM06.Lower.C7.N473
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 473 = base := by
  unfold coreData; simp only [show 473<NP by decide,ite_true,FM06.LowerSum7_473.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4780327≤q) (hi : q<4855561) :
    sumDiv q (wList anchor) 0 ≤ 1186614013146 ∨ Ankeny.Checker.checkGen q 473=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1186614013146) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4834830.fallback
    · exact Q4830210.fallback
    · exact Q4790940.fallback
    · exact Q4830210.fallback
    · exact Q4790940.fallback
    · exact Q4823910.fallback
    · exact Q4834830.fallback
    · exact Q4823910.fallback
    · exact Q4830210.fallback
    · exact Q4823910.fallback
    · exact Q4834830.fallback
    · exact Q4830210.fallback
    · exact Q4823910.fallback
    · exact Q4834830.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N473
namespace FM06.LowerSum7_474
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 474 = (292125621188908550015294472529793048951449858387376666033355364790467126404999569273620479537364200717743101396221457206814798990320524579316716007947898823550087585878169342803328589892808862998564831591128628833/63676681093824907018498964834234349064827409214328204384148041504893213610635589322643176957912803552923064951988228634797034798209748909781811237103751896154114235615127278838204828512617215627331840000000000000 : Rat) := by
  rw [ces_terms_cap 474 700 (by decide), primes_eq, entries_eq]
  exact s_0_475
end FM06.LowerSum7_474
namespace FM06.Lower.C7.N474
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 474 = base := by
  unfold coreData; simp only [show 474<NP by decide,ite_true,FM06.LowerSum7_474.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4855561≤q) (hi : q<4936794) :
    sumDiv q (wList anchor) 0 ≤ 1188643537194 ∨ Ankeny.Checker.checkGen q 474=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1188643537194) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4924920.fallback
    · exact Q4894890.fallback
    · exact Q4869480.fallback
    · exact Q4871790.fallback
    · exact Q4869480.fallback
    · exact Q4871790.fallback
    · exact Q4924920.fallback
    · exact Q4919460.fallback
    · exact Q4875780.fallback
    · exact Q4924920.fallback
    · exact Q4875780.fallback
    · exact Q4919460.fallback
    · exact Q4869480.fallback
    · exact Q4919460.fallback
    · exact Q4871790.fallback
    · exact Q4875780.fallback
    · exact Q4924920.fallback
    · exact Q4869480.fallback
    · exact Q4871790.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N474
namespace FM06.LowerSum7_475
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 475 = (73065120948437591938046703348351051333171943316689092984229052544777882476078441611166386554532197954644995979204334284283538273110166564271835741441575982591972925253841302219091837951641227124643975171678635137/15919170273456226754624741208558587266206852303582051096037010376223303402658897330660794239478200888230766237997057158699258699552437227445452809275937974038528558903781819709551207128154303906832960000000000000 : Rat) := by
  rw [ces_terms_cap 475 700 (by decide), primes_eq, entries_eq]
  exact s_0_476
end FM06.LowerSum7_475
namespace FM06.Lower.C7.N475
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 475 = base := by
  unfold coreData; simp only [show 475<NP by decide,ite_true,FM06.LowerSum7_475.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4936794≤q) (hi : q<5014491) :
    sumDiv q (wList anchor) 0 ≤ 1190796349096 ∨ Ankeny.Checker.checkGen q 475=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1190796349096) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4984980.fallback
    · exact Q4941090.fallback
    · exact Q4994220.fallback
    · exact Q4957260.fallback
    · exact Q4957260.fallback
    · exact Q4994220.fallback
    · exact Q4941090.fallback
    · exact Q4994220.fallback
    · exact Q4957260.fallback
    · exact Q4941090.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N475
namespace FM06.LowerSum7_476
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 476 = (584789559497984019568604591363916343962462822385722746387646877140649308794656648263597317674418996165717456551123947748937944186582791149734674074414641560868721009488843193041055599189265806774484770916738838041/127353362187649814036997929668468698129654818428656408768296083009786427221271178645286353915825607105846129903976457269594069596419497819563622474207503792308228471230254557676409657025234431254663680000000000000 : Rat) := by
  rw [ces_terms_cap 476 700 (by decide), primes_eq, entries_eq]
  exact s_0_477
end FM06.LowerSum7_476
namespace FM06.Lower.C7.N476
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 476 = base := by
  unfold coreData; simp only [show 476<NP by decide,ite_true,FM06.LowerSum7_476.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 5014491≤q) (hi : q<5098384) :
    sumDiv q (wList anchor) 0 ≤ 1192762028154 ∨ Ankeny.Checker.checkGen q 476=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1192762028154) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5015010.fallback
    · exact Q5065830.fallback
    · exact Q5047350.fallback
    · exact Q5091240.fallback
    · exact Q5047350.fallback
    · exact Q5065830.fallback
    · exact Q5065830.fallback
    · exact Q5047350.fallback
    · exact Q5091240.fallback
    · exact Q5032170.fallback
    · exact Q5032170.fallback
    · exact Q5032170.fallback
    · exact Q5047350.fallback
    · exact Q5091240.fallback
    · exact Q5032170.fallback
    · exact Q5047350.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N476
namespace FM06.LowerSum7_477
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 477 = (18283032038654214967553334529265878169956185947837362501373783239500929544248889611144678820677707817224320880221012052981621948886804522426260082636579535645802233036476793195920856014933463376288154891270739013/3979792568364056688656185302139646816551713075895512774009252594055825850664724332665198559869550222057691559499264289674814674888109306861363202318984493509632139725945454927387801782038575976708240000000000000 : Rat) := by
  rw [ces_terms_cap 477 700 (by decide), primes_eq, entries_eq]
  exact s_0_478
end FM06.LowerSum7_477
namespace FM06.Lower.C7.N477
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 477 = base := by
  unfold coreData; simp only [show 477<NP by decide,ite_true,FM06.LowerSum7_477.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 5098384≤q) (hi : q<5178624) :
    sumDiv q (wList anchor) 0 ≤ 1194906411538 ∨ Ankeny.Checker.checkGen q 477=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1194906411538) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5105100.fallback
    · exact Q5135130.fallback
    · exact Q5165160.fallback
    · exact Q5135130.fallback
    · exact Q5165160.fallback
    · exact Q5151510.fallback
    · exact Q5135130.fallback
    · exact Q5151510.fallback
    · exact Q5165160.fallback
    · exact Q5151510.fallback
    · exact Q5135130.fallback
    · exact Q5165160.fallback
    · exact Q5105100.fallback
    · exact Q5135130.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N477
namespace FM06.LowerSum7_478
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 478 = (292661685936187741856498337887243252140470858953948718788095126795539023159595750497439782243332240658308115599426837682979595630547029156229249940698881465712907290398403956901181409215270131722458202473164679583/63676681093824907018498964834234349064827409214328204384148041504893213610635589322643176957912803552923064951988228634797034798209748909781811237103751896154114235615127278838204828512617215627331840000000000000 : Rat) := by
  rw [ces_terms_cap 478 700 (by decide), primes_eq, entries_eq]
  exact s_0_479
end FM06.LowerSum7_478
namespace FM06.Lower.C7.N478
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 478 = base := by
  unfold coreData; simp only [show 478<NP by decide,ite_true,FM06.LowerSum7_478.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 5178624≤q) (hi : q<5265261) :
    sumDiv q (wList anchor) 0 ≤ 1196955021316 ∨ Ankeny.Checker.checkGen q 478=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1196955021316) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5225220.fallback
    · exact Q5222910.fallback
    · exact Q5262180.fallback
    · exact Q5179020.fallback
    · exact Q5225220.fallback
    · exact Q5179020.fallback
    · exact Q5262180.fallback
    · exact Q5225220.fallback
    · exact Q5222910.fallback
    · exact Q5225220.fallback
    · exact Q5222910.fallback
    · exact Q5225220.fallback
    · exact Q5222910.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N478
namespace FM06.LowerSum7_479
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 479 = (35062117808996628145611340473211841713296132501520056137733556883166052964716502990824060766303339002071635388801323209143188677224716939549486498156438916293194181771620824281565363525956513359709710858541788383533/7625282560985532615465251038899563300513082253415802475001727970210962329873611821386520440710058225462537028000590379016944917085617431946371895643174289564455179714911491640875028214385911571372987840000000000000 : Rat) := by
  rw [ces_terms_cap 479 700 (by decide), primes_eq, entries_eq]
  exact s_0_480
end FM06.LowerSum7_479
namespace FM06.Lower.C7.N479
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 479 = base := by
  unfold coreData; simp only [show 479<NP by decide,ite_true,FM06.LowerSum7_479.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 5265261≤q) (hi : q<5348128) :
    sumDiv q (wList anchor) 0 ≤ 1198999365911 ∨ Ankeny.Checker.checkGen q 479=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1198999365911) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5315310.fallback
    · exact Q5345340.fallback
    · exact Q5315310.fallback
    · exact Q5290740.fallback
    · exact Q5337150.fallback
    · exact Q5315310.fallback
    · exact Q5290740.fallback
    · exact Q5337150.fallback
    · exact Q5290740.fallback
    · exact Q5337150.fallback
    · exact Q5290740.fallback
    · exact Q5337150.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N479
namespace FM06.LowerSum7_480
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 480 = (4490001565158646280618465182601790109593140292442879367544526925929816483191794939161788459365973287229968946637863995527956368042634308561188024090105398530385649612749266065965647425936647733126706284292660842519399/976036167806148174779552132979144102465674528437222716800221180187003178223822313137474616410887452859204739584075568514168949386959031289135602642326309064250263003508670930032003611441396681135742443520000000000000 : Rat) := by
  rw [ces_terms_cap 480 700 (by decide), primes_eq, entries_eq]
  exact s_0_481
end FM06.LowerSum7_480
namespace FM06.Lower.C7.N480
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 480 = base := by
  unfold coreData; simp only [show 480<NP by decide,ite_true,FM06.LowerSum7_480.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 5348128≤q) (hi : q<5437603) :
    sumDiv q (wList anchor) 0 ≤ 1201046037736 ∨ Ankeny.Checker.checkGen q 480=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1201046037736) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5419260.fallback
    · exact Q5398470.fallback
    · exact Q5398470.fallback
    · exact Q5383560.fallback
    · exact Q5383560.fallback
    · exact Q5419260.fallback
    · exact Q5383560.fallback
    · exact Q5398470.fallback
    · exact Q5419260.fallback
    · exact Q5383560.fallback
    · exact Q5419260.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N480
namespace FM06.LowerSum7_481
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 481 = (70188180075594437517216868119937437177878190125128849757212383357326753654217285285275211385386695518638061324524516213222808249185521414406262569891294170783585692420012975733357781977512216628479607613112015314691/15250565121971065230930502077799126601026164506831604950003455940421924659747223642773040881420116450925074056001180758033889834171234863892743791286348579128910359429822983281750056428771823142745975680000000000000 : Rat) := by
  rw [ces_terms_cap 481 700 (by decide), primes_eq, entries_eq]
  exact s_0_482
end FM06.LowerSum7_481
namespace FM06.Lower.C7.N481
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 481 = base := by
  unfold coreData; simp only [show 481<NP by decide,ite_true,FM06.LowerSum7_481.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 5437603≤q) (hi : q<5528576) :
    sumDiv q (wList anchor) 0 ≤ 1202996599166 ∨ Ankeny.Checker.checkGen q 481=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1202996599166) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5525520.fallback
    · exact Q5495490.fallback
    · exact Q5442360.fallback
    · exact Q5495490.fallback
    · exact Q5462730.fallback
    · exact Q5462730.fallback
    · exact Q5495490.fallback
    · exact Q5442360.fallback
    · exact Q5462730.fallback
    · exact Q5525520.fallback
    · exact Q5442360.fallback
    · exact Q5462730.fallback
    · exact Q5525520.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N481
namespace FM06.LowerSum7_482
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 482 = (280879813228481342630075836198061317370707607527405462322442828591491397439158227391878339481304576221618654725382611042827126766777711920746177689291572641625867751140522715026952950770472152681718550967790891401139/61002260487884260923722008311196506404104658027326419800013823761687698638988894571092163525680465803700296224004723032135559336684939455570975165145394316515641437719291933127000225715087292570983902720000000000000 : Rat) := by
  rw [ces_terms_cap 482 700 (by decide), primes_eq, entries_eq]
  exact s_0_483
end FM06.LowerSum7_482
namespace FM06.Lower.C7.N482
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 482 = base := by
  unfold coreData; simp only [show 482<NP by decide,ite_true,FM06.LowerSum7_482.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 5528576≤q) (hi : q<5615588) :
    sumDiv q (wList anchor) 0 ≤ 1205126618083 ∨ Ankeny.Checker.checkGen q 482=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1205126618083) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5585580.fallback
    · exact Q5555550.fallback
    · exact Q5537070.fallback
    · exact Q5585580.fallback
    · exact Q5555550.fallback
    · exact Q5537070.fallback
    · exact Q5585580.fallback
    · exact Q5555550.fallback
    · exact Q5537070.fallback
    · exact Q5542680.fallback
    · exact Q5542680.fallback
    · exact Q5585580.fallback
    · exact Q5555550.fallback
    · exact Q5542680.fallback
    · exact Q5542680.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N482
namespace FM06.LowerSum7_483
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 483 = (2195362342889691972571620274200496260596604811330081501455070218405490312833761554038904188575530688725749760075111087135168658316200360544152208009935074436136737187554330550837899068614157129787492205055041761213/476580160061595788466578189931222706282067640838487654687607998138185145617100738836657527544378639091408564250036898688559057317851089496648243477698393097778448732181968227554689263399119473210811740000000000000 : Rat) := by
  rw [ces_terms_cap 483 700 (by decide), primes_eq, entries_eq]
  exact s_0_484
end FM06.LowerSum7_483
namespace FM06.Lower.C7.N483
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 483 = base := by
  unfold coreData; simp only [show 483<NP by decide,ite_true,FM06.LowerSum7_483.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 5615588≤q) (hi : q<5703968) :
    sumDiv q (wList anchor) 0 ≤ 1207252543791 ∨ Ankeny.Checker.checkGen q 483=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1207252543791) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5615610.fallback
    · exact Q5645640.fallback
    · exact Q5694150.fallback
    · exact Q5661810.fallback
    · exact Q5661810.fallback
    · exact Q5645640.fallback
    · exact Q5645640.fallback
    · exact Q5694150.fallback
    · exact Q5661810.fallback
    · exact Q5694150.fallback
    · exact Q5615610.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N483
namespace FM06.LowerSum7_484
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 484 = (6184913318068028448947234118948973029889451131051476575113594499286509665254303774132593885409018766397332488915132599065757234631576592489257934989723366846171228350772087059409691898392532872335249754735027001596183/1342049730733453740321884182846323140890302476601181235600304122757129370057755680564027597564970247681406516928103906706982305407068668022561453633198674963344111629824422528794004965731920436561645859840000000000000 : Rat) := by
  rw [ces_terms_cap 484 700 (by decide), primes_eq, entries_eq]
  exact s_0_485
end FM06.LowerSum7_484
namespace FM06.Lower.C7.N484
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 484 = base := by
  unfold coreData; simp only [show 484<NP by decide,ite_true,FM06.LowerSum7_484.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 5703968≤q) (hi : q<5799396) :
    sumDiv q (wList anchor) 0 ≤ 1209282304147 ∨ Ankeny.Checker.checkGen q 484=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1209282304147) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q5705700.fallback
    · exact Q5754840.fallback
    · exact Q5754840.fallback
    · exact Q5754840.fallback
    · exact Q5705700.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N484
namespace FM06.LowerSum7_485
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 485 = (70314486859887080021345592475042954896913069026079386886103039580363604211626232858212844537888255887475193992465034282396211954664226277961692284299794896542173405953924174556198026552200925768437665527329013518041/15250565121971065230930502077799126601026164506831604950003455940421924659747223642773040881420116450925074056001180758033889834171234863892743791286348579128910359429822983281750056428771823142745975680000000000000 : Rat) := by
  rw [ces_terms_cap 485 700 (by decide), primes_eq, entries_eq]
  exact s_0_486
end FM06.LowerSum7_485
namespace FM06.Lower.C7.N485
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 485 = base := by
  unfold coreData; simp only [show 485<NP by decide,ite_true,FM06.LowerSum7_485.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 5799396≤q) (hi : q<5896423) :
    sumDiv q (wList anchor) 0 ≤ 1211215736447 ∨ Ankeny.Checker.checkGen q 485=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1211215736447) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q5825820.fallback
    · exact Q5811960.fallback
    · exact Q5811960.fallback
    · exact Q5811960.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N485
namespace FM06.LowerSum7_486
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 486 = (844148864313982991394949062878328755200338166284293434972720460416713405589599385549066489679061851744829863794021085408954587791373536566220317859933889678813986366569381987475525439863604128334337331122629496388167/183006781463652782771166024933589519212313974081979259400041471285063095916966683713276490577041397411100888672014169096406678010054818366712925495436182949546924313157875799381000677145261877712951708160000000000000 : Rat) := by
  rw [ces_terms_cap 486 700 (by decide), primes_eq, entries_eq]
  exact s_0_487
end FM06.LowerSum7_486
namespace FM06.Lower.C7.N486
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 486 = base := by
  unfold coreData; simp only [show 486<NP by decide,ite_true,FM06.LowerSum7_486.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 5896423≤q) (hi : q<5989226) :
    sumDiv q (wList anchor) 0 ≤ 1213292487954 ∨ Ankeny.Checker.checkGen q 486=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1213292487954) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5969040.fallback
    · exact Q5965050.fallback
    · exact Q5965050.fallback
    · exact Q5969040.fallback
    · exact Q5965050.fallback
    · exact Q5969040.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N486
namespace FM06.LowerSum7_487
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 487 = (17136765941193694246319130871374398023112276495689632796515191548638718905059413646620578031564102942952874940485083145581579406544553358526212494384622269580489396902233358162880758875567242698694528020089208825595821/3713512607199954383731577255944087327349871057413495805325841521492738654648448957015235454625798355800255532636287514581252174620695689357883113178225879017889672521161896429106138740405938935258645078080000000000000 : Rat) := by
  rw [ces_terms_cap 487 700 (by decide), primes_eq, entries_eq]
  exact s_0_488
end FM06.LowerSum7_487
namespace FM06.Lower.C7.N487
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 487 = base := by
  unfold coreData; simp only [show 487<NP by decide,ite_true,FM06.LowerSum7_487.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 5989226≤q) (hi : q<6083488) :
    sumDiv q (wList anchor) 0 ≤ 1215401864600 ∨ Ankeny.Checker.checkGen q 487=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1215401864600) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q6036030.fallback
    · exact Q6056820.fallback
    · exact Q6036030.fallback
    · exact Q6016920.fallback
    · exact Q6016920.fallback
    · exact Q6056820.fallback
    · exact Q6016920.fallback
    · exact Q6056820.fallback
    · exact Q6016920.fallback
    · exact Q6056820.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N487
namespace FM06.LowerSum7_488
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 488 = (548621124662710964229023770576319972677912561831680216314896161864543783083160677517660915297583306117099585858244847521801937336307660596666780346042271593883788499465362576944995311403360561001572598842872913430193897/118832403430398540279410472190210794475195873837231865770426928687767636948750366624487534548025547385608177044361200466600069587862262059452259621703228128572469520677180685731396439692990045928276642498560000000000000 : Rat) := by
  rw [ces_terms_cap 488 700 (by decide), primes_eq, entries_eq]
  exact s_0_489
end FM06.LowerSum7_488
namespace FM06.Lower.C7.N488
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 488 = base := by
  unfold coreData; simp only [show 488<NP by decide,ite_true,FM06.LowerSum7_488.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 6083488≤q) (hi : q<6185267) :
    sumDiv q (wList anchor) 0 ≤ 1217421281151 ∨ Ankeny.Checker.checkGen q 488=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1217421281151) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q6126120.fallback
    · exact Q6096090.fallback
    · exact Q6156150.fallback
    · exact Q6086850.fallback
    · exact Q6163080.fallback
    · exact Q6156150.fallback
    · exact Q6172530.fallback
    · exact Q6156150.fallback
    · exact Q6086850.fallback
    · exact Q6163080.fallback
    · exact Q6126120.fallback
    · exact Q6096090.fallback
    · exact Q6086850.fallback
    · exact Q6163080.fallback
    · exact Q6172530.fallback
    · exact Q6126120.fallback
    · exact Q6096090.fallback
    · exact Q6172530.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N488
namespace FM06.LowerSum7_489
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 489 = (34304046171171187366166904982488455335053801564275645912889303282951039988844442610979290041736493674247391708221809233197259377383174489145485954147150259009231954774257313584864733846221881048195211120344291049307767/7427025214399908767463154511888174654699742114826991610651683042985477309296897914030470909251596711600511065272575029162504349241391378715766226356451758035779345042323792858212277480811877870517290156160000000000000 : Rat) := by
  rw [ces_terms_cap 489 700 (by decide), primes_eq, entries_eq]
  exact s_0_490
end FM06.LowerSum7_489
namespace FM06.Lower.C7.N489
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 489 = base := by
  unfold coreData; simp only [show 489<NP by decide,ite_true,FM06.LowerSum7_489.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 6185267≤q) (hi : q<6282615) :
    sumDiv q (wList anchor) 0 ≤ 1219528896287 ∨ Ankeny.Checker.checkGen q 489=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1219528896287) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q6276270.fallback
    · exact Q6216210.fallback
    · exact Q6216210.fallback
    · exact Q6276270.fallback
    · exact Q6216210.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N489
namespace FM06.LowerSum7_490
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 490 = (137276839617899892531640882206497552253112528930574164124093107541694136531048687422441532606057142668101320179301727188995596590394783691313865000829580977123047367636980359911635532275938796363975120089706879890629243/29708100857599635069852618047552698618798968459307966442606732171941909237187591656121883637006386846402044261090300116650017396965565514863064905425807032143117380169295171432849109923247511482069160624640000000000000 : Rat) := by
  rw [ces_terms_cap 490 700 (by decide), primes_eq, entries_eq]
  exact s_0_491
end FM06.LowerSum7_490
namespace FM06.Lower.C7.N490
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 490 = base := by
  unfold coreData; simp only [show 490<NP by decide,ite_true,FM06.LowerSum7_490.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 6282615≤q) (hi : q<6291456) :
    sumDiv q (wList anchor) 0 ≤ 1223482278169 ∨ Ankeny.Checker.checkGen q 490=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1223482278169) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp at bad
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C7.N490
namespace FM06.Lower.C7
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N465.blocks
theorem partOK0 : accepted 1024 part0 := N465.all_blocks
def part1 : BlockList := N466.blocks
theorem partOK1 : accepted 1024 part1 := N466.all_blocks
def part2 : BlockList := N467.blocks
theorem partOK2 : accepted 1024 part2 := N467.all_blocks
def part3 : BlockList := N468.blocks
theorem partOK3 : accepted 1024 part3 := N468.all_blocks
def part4 : BlockList := N469.blocks
theorem partOK4 : accepted 1024 part4 := N469.all_blocks
def part5 : BlockList := N470.blocks
theorem partOK5 : accepted 1024 part5 := N470.all_blocks
def part6 : BlockList := N471.blocks
theorem partOK6 : accepted 1024 part6 := N471.all_blocks
def part7 : BlockList := N472.blocks
theorem partOK7 : accepted 1024 part7 := N472.all_blocks
def part8 : BlockList := N473.blocks
theorem partOK8 : accepted 1024 part8 := N473.all_blocks
def part9 : BlockList := N474.blocks
theorem partOK9 : accepted 1024 part9 := N474.all_blocks
def part10 : BlockList := N475.blocks
theorem partOK10 : accepted 1024 part10 := N475.all_blocks
def part11 : BlockList := N476.blocks
theorem partOK11 : accepted 1024 part11 := N476.all_blocks
def part12 : BlockList := N477.blocks
theorem partOK12 : accepted 1024 part12 := N477.all_blocks
def part13 : BlockList := N478.blocks
theorem partOK13 : accepted 1024 part13 := N478.all_blocks
def part14 : BlockList := N479.blocks
theorem partOK14 : accepted 1024 part14 := N479.all_blocks
def part15 : BlockList := N480.blocks
theorem partOK15 : accepted 1024 part15 := N480.all_blocks
def part16 : BlockList := N481.blocks
theorem partOK16 : accepted 1024 part16 := N481.all_blocks
def part17 : BlockList := N482.blocks
theorem partOK17 : accepted 1024 part17 := N482.all_blocks
def part18 : BlockList := N483.blocks
theorem partOK18 : accepted 1024 part18 := N483.all_blocks
def part19 : BlockList := N484.blocks
theorem partOK19 : accepted 1024 part19 := N484.all_blocks
def part20 : BlockList := N485.blocks
theorem partOK20 : accepted 1024 part20 := N485.all_blocks
def part21 : BlockList := N486.blocks
theorem partOK21 : accepted 1024 part21 := N486.all_blocks
def part22 : BlockList := N487.blocks
theorem partOK22 : accepted 1024 part22 := N487.all_blocks
def part23 : BlockList := N488.blocks
theorem partOK23 : accepted 1024 part23 := N488.all_blocks
def part24 : BlockList := N489.blocks
theorem partOK24 : accepted 1024 part24 := N489.all_blocks
def part25 : BlockList := N490.blocks
theorem partOK25 : accepted 1024 part25 := N490.all_blocks
def schedule : BlockList := ((((part0 ++ (part1 ++ part2)) ++ (part3 ++ (part4 ++ part5))) ++ ((part6 ++ (part7 ++ part8)) ++ ((part9 ++ part10) ++ (part11 ++ part12)))) ++ (((part13 ++ (part14 ++ part15)) ++ (part16 ++ (part17 ++ part18))) ++ ((part19 ++ (part20 ++ part21)) ++ ((part22 ++ part23) ++ (part24 ++ part25)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join partOK0 (join partOK1 partOK2)) (join partOK3 (join partOK4 partOK5))) (join (join partOK6 (join partOK7 partOK8)) (join (join partOK9 partOK10) (join partOK11 partOK12)))) (join (join (join partOK13 (join partOK14 partOK15)) (join partOK16 (join partOK17 partOK18))) (join (join partOK19 (join partOK20 partOK21)) (join (join partOK22 partOK23) (join partOK24 partOK25)))))
theorem row_count : schedule.length = 416 := by decide +kernel
theorem closed : checkChunk 1024 10 4194304 6291456 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 4194304 ≤ q → q < 6291456 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C7
namespace FM06.Lower.C6
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q3148530
abbrev gs := gensFor 3148530 447 3148530
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3148530 gs 1 := initial_cover _ _
theorem level2 : Covers 3148530 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3148530 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3148530 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3148530 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3148530 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level66990 : Covers 3148530 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3148530 : Covers 3148530 gs 3148530 :=
  enlarge_seeds (n:=47) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) step66990
theorem fallback : checkGen 3148530 447 = true := check_of_cover (by decide) level3148530
#print axioms fallback
end Q3148530
namespace Q3164070
abbrev gs := gensFor 3164070 447 3164070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3164070 gs 1 := initial_cover _ _
theorem level2 : Covers 3164070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3164070 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3164070 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3164070 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3164070 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 3164070 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3164070 : Covers 3164070 gs 3164070 :=
  enlarge_seeds (n:=61) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 3164070 447 = true := check_of_cover (by decide) level3164070
#print axioms fallback
end Q3164070
namespace Q3183180
abbrev gs := gensFor 3183180 448 3183180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3183180 gs 1 := initial_cover _ _
theorem level4 : Covers 3183180 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3183180 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3183180 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3183180 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 3183180 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 3183180 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level3183180 : Covers 3183180 gs 3183180 :=
  enlarge_seeds (n:=53) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 3183180 448 = true := check_of_cover (by decide) level3183180
#print axioms fallback
end Q3183180
namespace Q3213210
abbrev gs := gensFor 3213210 448 3213210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3213210 gs 1 := initial_cover _ _
theorem level2 : Covers 3213210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3213210 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3213210 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3213210 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3213210 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 3213210 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3213210 : Covers 3213210 gs 3213210 :=
  enlarge_seeds (n:=107) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 3213210 448 = true := check_of_cover (by decide) level3213210
#print axioms fallback
end Q3213210
namespace Q3203970
abbrev gs := gensFor 3203970 448 3203970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3203970 gs 1 := initial_cover _ _
theorem level2 : Covers 3203970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3203970 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3203970 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3203970 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3203970 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 3203970 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3203970 : Covers 3203970 gs 3203970 :=
  enlarge_seeds (n:=73) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 3203970 448 = true := check_of_cover (by decide) level3203970
#print axioms fallback
end Q3203970
namespace Q3202290
abbrev gs := gensFor 3202290 448 3202290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3202290 gs 1 := initial_cover _ _
theorem level2 : Covers 3202290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 3202290 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 3202290 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 3202290 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level8190 : Covers 3202290 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level139230 : Covers 3202290 gs 139230 :=
  enlarge_seeds (n:=17) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) step8190
theorem level3202290 : Covers 3202290 gs 3202290 :=
  enlarge_seeds (n:=23) (ws:=words139230) level139230 ok (by decide) (by decide) (by decide) step139230
theorem fallback : checkGen 3202290 448 = true := check_of_cover (by decide) level3202290
#print axioms fallback
end Q3202290
namespace Q3215940
abbrev gs := gensFor 3215940 448 3215940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3215940 gs 1 := initial_cover _ _
theorem level4 : Covers 3215940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3215940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3215940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3215940 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 3215940 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level103740 : Covers 3215940 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level3215940 : Covers 3215940 gs 3215940 :=
  enlarge_seeds (n:=31) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) step103740
theorem fallback : checkGen 3215940 448 = true := check_of_cover (by decide) level3215940
#print axioms fallback
end Q3215940
namespace Q3188010
abbrev gs := gensFor 3188010 448 3188010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3188010 gs 1 := initial_cover _ _
theorem level2 : Covers 3188010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3188010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3188010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3188010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 3188010 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level67830 : Covers 3188010 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level3188010 : Covers 3188010 gs 3188010 :=
  enlarge_seeds (n:=47) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) step67830
theorem fallback : checkGen 3188010 448 = true := check_of_cover (by decide) level3188010
#print axioms fallback
end Q3188010
namespace Q3209430
abbrev gs := gensFor 3209430 448 3209430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3209430 gs 1 := initial_cover _ _
theorem level2 : Covers 3209430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3209430 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3209430 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3209430 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 3209430 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level103530 : Covers 3209430 gs 103530 :=
  enlarge_seeds (n:=29) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level3209430 : Covers 3209430 gs 3209430 :=
  enlarge_seeds (n:=31) (ws:=words103530) level103530 ok (by decide) (by decide) (by decide) step103530
theorem fallback : checkGen 3209430 448 = true := check_of_cover (by decide) level3209430
#print axioms fallback
end Q3209430
namespace Q3220140
abbrev gs := gensFor 3220140 449 3220140
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3220140 gs 1 := initial_cover _ _
theorem level4 : Covers 3220140 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3220140 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3220140 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3220140 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 3220140 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level78540 : Covers 3220140 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level3220140 : Covers 3220140 gs 3220140 :=
  enlarge_seeds (n:=41) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) step78540
theorem fallback : checkGen 3220140 449 = true := check_of_cover (by decide) level3220140
#print axioms fallback
end Q3220140
namespace Q3259410
abbrev gs := gensFor 3259410 449 3259410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3259410 gs 1 := initial_cover _ _
theorem level2 : Covers 3259410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3259410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3259410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3259410 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3259410 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 3259410 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3259410 : Covers 3259410 gs 3259410 :=
  enlarge_seeds (n:=83) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 3259410 449 = true := check_of_cover (by decide) level3259410
#print axioms fallback
end Q3259410
namespace Q3247860
abbrev gs := gensFor 3247860 449 3247860
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3247860 gs 1 := initial_cover _ _
theorem level4 : Covers 3247860 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3247860 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3247860 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3247860 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 3247860 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level87780 : Covers 3247860 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level3247860 : Covers 3247860 gs 3247860 :=
  enlarge_seeds (n:=37) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) step87780
theorem fallback : checkGen 3247860 449 = true := check_of_cover (by decide) level3247860
#print axioms fallback
end Q3247860
namespace Q3240930
abbrev gs := gensFor 3240930 449 3240930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3240930 gs 1 := initial_cover _ _
theorem level2 : Covers 3240930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3240930 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3240930 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3240930 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3240930 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 3240930 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3240930 : Covers 3240930 gs 3240930 :=
  enlarge_seeds (n:=61) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 3240930 449 = true := check_of_cover (by decide) level3240930
#print axioms fallback
end Q3240930
namespace Q3245970
abbrev gs := gensFor 3245970 449 3245970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3245970 gs 1 := initial_cover _ _
theorem level2 : Covers 3245970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3245970 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3245970 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3245970 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3245970 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level79170 : Covers 3245970 gs 79170 :=
  enlarge_seeds (n:=29) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3245970 : Covers 3245970 gs 3245970 :=
  enlarge_seeds (n:=41) (ws:=words79170) level79170 ok (by decide) (by decide) (by decide) step79170
theorem fallback : checkGen 3245970 449 = true := check_of_cover (by decide) level3245970
#print axioms fallback
end Q3245970
namespace Q3273270
abbrev gs := gensFor 3273270 450 3273270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3273270 gs 1 := initial_cover _ _
theorem level2 : Covers 3273270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3273270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3273270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3273270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3273270 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 3273270 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3273270 : Covers 3273270 gs 3273270 :=
  enlarge_seeds (n:=109) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 3273270 450 = true := check_of_cover (by decide) level3273270
#print axioms fallback
end Q3273270
namespace Q3294060
abbrev gs := gensFor 3294060 450 3294060
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3294060 gs 1 := initial_cover _ _
theorem level4 : Covers 3294060 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3294060 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3294060 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3294060 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 3294060 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level106260 : Covers 3294060 gs 106260 :=
  enlarge_seeds (n:=23) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level3294060 : Covers 3294060 gs 3294060 :=
  enlarge_seeds (n:=31) (ws:=words106260) level106260 ok (by decide) (by decide) (by decide) step106260
theorem fallback : checkGen 3294060 450 = true := check_of_cover (by decide) level3294060
#print axioms fallback
end Q3294060
namespace Q3295110
abbrev gs := gensFor 3295110 450 3295110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3295110 gs 1 := initial_cover _ _
theorem level2 : Covers 3295110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3295110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3295110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3295110 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3295110 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 3295110 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3295110 : Covers 3295110 gs 3295110 :=
  enlarge_seeds (n:=71) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 3295110 450 = true := check_of_cover (by decide) level3295110
#print axioms fallback
end Q3295110
namespace Q3304290
abbrev gs := gensFor 3304290 450 3304290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3304290 gs 1 := initial_cover _ _
theorem level2 : Covers 3304290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3304290 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3304290 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 3304290 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level5610 : Covers 3304290 gs 5610 :=
  enlarge_seeds (n:=17) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level106590 : Covers 3304290 gs 106590 :=
  enlarge_seeds (n:=19) (ws:=words5610) level5610 ok (by decide) (by decide) (by decide) step5610
theorem level3304290 : Covers 3304290 gs 3304290 :=
  enlarge_seeds (n:=31) (ws:=words106590) level106590 ok (by decide) (by decide) (by decide) step106590
theorem fallback : checkGen 3304290 450 = true := check_of_cover (by decide) level3304290
#print axioms fallback
end Q3304290
namespace Q3333330
abbrev gs := gensFor 3333330 451 3333330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3333330 gs 1 := initial_cover _ _
theorem level2 : Covers 3333330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 3333330 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 3333330 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 3333330 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 3333330 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 3333330 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level3333330 : Covers 3333330 gs 3333330 :=
  enlarge_seeds (n:=37) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 3333330 451 = true := check_of_cover (by decide) level3333330
#print axioms fallback
end Q3333330
namespace Q3377220
abbrev gs := gensFor 3377220 451 3377220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3377220 gs 1 := initial_cover _ _
theorem level4 : Covers 3377220 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3377220 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3377220 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3377220 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 3377220 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level78540 : Covers 3377220 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level3377220 : Covers 3377220 gs 3377220 :=
  enlarge_seeds (n:=43) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) step78540
theorem fallback : checkGen 3377220 451 = true := check_of_cover (by decide) level3377220
#print axioms fallback
end Q3377220
namespace Q3365670
abbrev gs := gensFor 3365670 451 3365670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3365670 gs 1 := initial_cover _ _
theorem level2 : Covers 3365670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3365670 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3365670 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3365670 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3365670 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level71610 : Covers 3365670 gs 71610 :=
  enlarge_seeds (n:=31) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3365670 : Covers 3365670 gs 3365670 :=
  enlarge_seeds (n:=47) (ws:=words71610) level71610 ok (by decide) (by decide) (by decide) step71610
theorem fallback : checkGen 3365670 451 = true := check_of_cover (by decide) level3365670
#print axioms fallback
end Q3365670
namespace Q3327870
abbrev gs := gensFor 3327870 451 3327870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3327870 gs 1 := initial_cover _ _
theorem level2 : Covers 3327870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3327870 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3327870 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3327870 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3327870 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level62790 : Covers 3327870 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3327870 : Covers 3327870 gs 3327870 :=
  enlarge_seeds (n:=53) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) step62790
theorem fallback : checkGen 3327870 451 = true := check_of_cover (by decide) level3327870
#print axioms fallback
end Q3327870
namespace Q3366510
abbrev gs := gensFor 3366510 451 3366510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3366510 gs 1 := initial_cover _ _
theorem level2 : Covers 3366510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3366510 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3366510 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3366510 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 3366510 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level82110 : Covers 3366510 gs 82110 :=
  enlarge_seeds (n:=23) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level3366510 : Covers 3366510 gs 3366510 :=
  enlarge_seeds (n:=41) (ws:=words82110) level82110 ok (by decide) (by decide) (by decide) step82110
theorem fallback : checkGen 3366510 451 = true := check_of_cover (by decide) level3366510
#print axioms fallback
end Q3366510
namespace Q3354780
abbrev gs := gensFor 3354780 451 3354780
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3354780 gs 1 := initial_cover _ _
theorem level4 : Covers 3354780 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3354780 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3354780 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level660 : Covers 3354780 gs 660 :=
  enlarge_seeds (n:=11) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level8580 : Covers 3354780 gs 8580 :=
  enlarge_seeds (n:=13) (ws:=words660) level660 ok (by decide) (by decide) (by decide) step660
theorem level145860 : Covers 3354780 gs 145860 :=
  enlarge_seeds (n:=17) (ws:=words8580) level8580 ok (by decide) (by decide) (by decide) step8580
theorem level3354780 : Covers 3354780 gs 3354780 :=
  enlarge_seeds (n:=23) (ws:=words145860) level145860 ok (by decide) (by decide) (by decide) step145860
theorem fallback : checkGen 3354780 451 = true := check_of_cover (by decide) level3354780
#print axioms fallback
end Q3354780
namespace Q3341910
abbrev gs := gensFor 3341910 451 3341910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3341910 gs 1 := initial_cover _ _
theorem level2 : Covers 3341910 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3341910 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3341910 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 3341910 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 3341910 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level81510 : Covers 3341910 gs 81510 :=
  enlarge_seeds (n:=19) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level3341910 : Covers 3341910 gs 3341910 :=
  enlarge_seeds (n:=41) (ws:=words81510) level81510 ok (by decide) (by decide) (by decide) step81510
theorem fallback : checkGen 3341910 451 = true := check_of_cover (by decide) level3341910
#print axioms fallback
end Q3341910
namespace Q3423420
abbrev gs := gensFor 3423420 452 3423420
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3423420 gs 1 := initial_cover _ _
theorem level4 : Covers 3423420 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 3423420 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 3423420 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 3423420 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level13860 : Covers 3423420 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level180180 : Covers 3423420 gs 180180 :=
  enlarge_seeds (n:=13) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) step13860
theorem level3423420 : Covers 3423420 gs 3423420 :=
  enlarge_seeds (n:=19) (ws:=words180180) level180180 ok (by decide) (by decide) (by decide) step180180
theorem fallback : checkGen 3423420 452 = true := check_of_cover (by decide) level3423420
#print axioms fallback
end Q3423420
namespace Q3393390
abbrev gs := gensFor 3393390 452 3393390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3393390 gs 1 := initial_cover _ _
theorem level2 : Covers 3393390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3393390 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3393390 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3393390 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3393390 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 3393390 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3393390 : Covers 3393390 gs 3393390 :=
  enlarge_seeds (n:=113) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 3393390 452 = true := check_of_cover (by decide) level3393390
#print axioms fallback
end Q3393390
namespace Q3416490
abbrev gs := gensFor 3416490 452 3416490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3416490 gs 1 := initial_cover _ _
theorem level2 : Covers 3416490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 3416490 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 3416490 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 3416490 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 3416490 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level117810 : Covers 3416490 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level3416490 : Covers 3416490 gs 3416490 :=
  enlarge_seeds (n:=29) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) step117810
theorem fallback : checkGen 3416490 452 = true := check_of_cover (by decide) level3416490
#print axioms fallback
end Q3416490
namespace Q3434340
abbrev gs := gensFor 3434340 452 3434340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3434340 gs 1 := initial_cover _ _
theorem level4 : Covers 3434340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3434340 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3434340 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3434340 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 3434340 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level92820 : Covers 3434340 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level3434340 : Covers 3434340 gs 3434340 :=
  enlarge_seeds (n:=37) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) step92820
theorem fallback : checkGen 3434340 452 = true := check_of_cover (by decide) level3434340
#print axioms fallback
end Q3434340
namespace Q3387930
abbrev gs := gensFor 3387930 452 3387930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3387930 gs 1 := initial_cover _ _
theorem level2 : Covers 3387930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3387930 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3387930 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3387930 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3387930 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 3387930 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3387930 : Covers 3387930 gs 3387930 :=
  enlarge_seeds (n:=73) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 3387930 452 = true := check_of_cover (by decide) level3387930
#print axioms fallback
end Q3387930
namespace Q3404310
abbrev gs := gensFor 3404310 452 3404310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3404310 gs 1 := initial_cover _ _
theorem level2 : Covers 3404310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3404310 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3404310 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3404310 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3404310 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level79170 : Covers 3404310 gs 79170 :=
  enlarge_seeds (n:=29) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3404310 : Covers 3404310 gs 3404310 :=
  enlarge_seeds (n:=43) (ws:=words79170) level79170 ok (by decide) (by decide) (by decide) step79170
theorem fallback : checkGen 3404310 452 = true := check_of_cover (by decide) level3404310
#print axioms fallback
end Q3404310
namespace Q3395490
abbrev gs := gensFor 3395490 452 3395490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3395490 gs 1 := initial_cover _ _
theorem level2 : Covers 3395490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3395490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3395490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3395490 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3990 : Covers 3395490 gs 3990 :=
  enlarge_seeds (n:=19) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level91770 : Covers 3395490 gs 91770 :=
  enlarge_seeds (n:=23) (ws:=words3990) level3990 ok (by decide) (by decide) (by decide) step3990
theorem level3395490 : Covers 3395490 gs 3395490 :=
  enlarge_seeds (n:=37) (ws:=words91770) level91770 ok (by decide) (by decide) (by decide) step91770
theorem fallback : checkGen 3395490 452 = true := check_of_cover (by decide) level3395490
#print axioms fallback
end Q3395490
namespace Q3427710
abbrev gs := gensFor 3427710 452 3427710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3427710 gs 1 := initial_cover _ _
theorem level2 : Covers 3427710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3427710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3427710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 3427710 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 3427710 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level72930 : Covers 3427710 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level3427710 : Covers 3427710 gs 3427710 :=
  enlarge_seeds (n:=47) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) step72930
theorem fallback : checkGen 3427710 452 = true := check_of_cover (by decide) level3427710
#print axioms fallback
end Q3427710
namespace Q3453450
abbrev gs := gensFor 3453450 453 3453450
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3453450 gs 1 := initial_cover _ _
theorem level2 : Covers 3453450 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3453450 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 3453450 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 3453450 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 3453450 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level150150 : Covers 3453450 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem level3453450 : Covers 3453450 gs 3453450 :=
  enlarge_seeds (n:=23) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) step150150
theorem fallback : checkGen 3453450 453 = true := check_of_cover (by decide) level3453450
#print axioms fallback
end Q3453450
namespace Q3483480
abbrev gs := gensFor 3483480 453 3483480
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3483480 gs 1 := initial_cover _ _
theorem level8 : Covers 3483480 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 3483480 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 3483480 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 3483480 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 3483480 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level120120 : Covers 3483480 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level3483480 : Covers 3483480 gs 3483480 :=
  enlarge_seeds (n:=29) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) step120120
theorem fallback : checkGen 3483480 453 = true := check_of_cover (by decide) level3483480
#print axioms fallback
end Q3483480
namespace Q3495030
abbrev gs := gensFor 3495030 453 3495030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3495030 gs 1 := initial_cover _ _
theorem level2 : Covers 3495030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3495030 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3495030 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3495030 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3495030 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 3495030 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3495030 : Covers 3495030 gs 3495030 :=
  enlarge_seeds (n:=89) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 3495030 453 = true := check_of_cover (by decide) level3495030
#print axioms fallback
end Q3495030
namespace Q3467310
abbrev gs := gensFor 3467310 453 3467310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3467310 gs 1 := initial_cover _ _
theorem level2 : Covers 3467310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3467310 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3467310 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3467310 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3467310 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 3467310 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3467310 : Covers 3467310 gs 3467310 :=
  enlarge_seeds (n:=79) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 3467310 453 = true := check_of_cover (by decide) level3467310
#print axioms fallback
end Q3467310
namespace Q3475290
abbrev gs := gensFor 3475290 453 3475290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3475290 gs 1 := initial_cover _ _
theorem level2 : Covers 3475290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3475290 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3475290 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3475290 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3475290 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 3475290 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3475290 : Covers 3475290 gs 3475290 :=
  enlarge_seeds (n:=67) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 3475290 453 = true := check_of_cover (by decide) level3475290
#print axioms fallback
end Q3475290
namespace Q3469830
abbrev gs := gensFor 3469830 453 3469830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3469830 gs 1 := initial_cover _ _
theorem level2 : Covers 3469830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3469830 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3469830 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3469830 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3469830 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level84630 : Covers 3469830 gs 84630 :=
  enlarge_seeds (n:=31) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3469830 : Covers 3469830 gs 3469830 :=
  enlarge_seeds (n:=41) (ws:=words84630) level84630 ok (by decide) (by decide) (by decide) step84630
theorem fallback : checkGen 3469830 453 = true := check_of_cover (by decide) level3469830
#print axioms fallback
end Q3469830
namespace Q3543540
abbrev gs := gensFor 3543540 454 3543540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3543540 gs 1 := initial_cover _ _
theorem level4 : Covers 3543540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3543540 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3543540 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3543540 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 3543540 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 3543540 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level3543540 : Covers 3543540 gs 3543540 :=
  enlarge_seeds (n:=59) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 3543540 454 = true := check_of_cover (by decide) level3543540
#print axioms fallback
end Q3543540
namespace Q3550470
abbrev gs := gensFor 3550470 454 3550470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3550470 gs 1 := initial_cover _ _
theorem level2 : Covers 3550470 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3550470 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3550470 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3550470 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3550470 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level66990 : Covers 3550470 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3550470 : Covers 3550470 gs 3550470 :=
  enlarge_seeds (n:=53) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) step66990
theorem fallback : checkGen 3550470 454 = true := check_of_cover (by decide) level3550470
#print axioms fallback
end Q3550470
namespace Q3504270
abbrev gs := gensFor 3504270 454 3504270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3504270 gs 1 := initial_cover _ _
theorem level2 : Covers 3504270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3504270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3504270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3504270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3504270 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level85470 : Covers 3504270 gs 85470 :=
  enlarge_seeds (n:=37) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3504270 : Covers 3504270 gs 3504270 :=
  enlarge_seeds (n:=41) (ws:=words85470) level85470 ok (by decide) (by decide) (by decide) step85470
theorem fallback : checkGen 3504270 454 = true := check_of_cover (by decide) level3504270
#print axioms fallback
end Q3504270
namespace Q3527160
abbrev gs := gensFor 3527160 454 3527160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3527160 gs 1 := initial_cover _ _
theorem level8 : Covers 3527160 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 3527160 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 3527160 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 3527160 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level10920 : Covers 3527160 gs 10920 :=
  enlarge_seeds (n:=13) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level185640 : Covers 3527160 gs 185640 :=
  enlarge_seeds (n:=17) (ws:=words10920) level10920 ok (by decide) (by decide) (by decide) step10920
theorem level3527160 : Covers 3527160 gs 3527160 :=
  enlarge_seeds (n:=19) (ws:=words185640) level185640 ok (by decide) (by decide) (by decide) step185640
theorem fallback : checkGen 3527160 454 = true := check_of_cover (by decide) level3527160
#print axioms fallback
end Q3527160
namespace Q3530730
abbrev gs := gensFor 3530730 454 3530730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3530730 gs 1 := initial_cover _ _
theorem level2 : Covers 3530730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3530730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3530730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3530730 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 3530730 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level82110 : Covers 3530730 gs 82110 :=
  enlarge_seeds (n:=23) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level3530730 : Covers 3530730 gs 3530730 :=
  enlarge_seeds (n:=43) (ws:=words82110) level82110 ok (by decide) (by decide) (by decide) step82110
theorem fallback : checkGen 3530730 454 = true := check_of_cover (by decide) level3530730
#print axioms fallback
end Q3530730
namespace Q3504930
abbrev gs := gensFor 3504930 454 3504930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3504930 gs 1 := initial_cover _ _
theorem level2 : Covers 3504930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3504930 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3504930 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 3504930 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 3504930 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level81510 : Covers 3504930 gs 81510 :=
  enlarge_seeds (n:=19) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level3504930 : Covers 3504930 gs 3504930 :=
  enlarge_seeds (n:=43) (ws:=words81510) level81510 ok (by decide) (by decide) (by decide) step81510
theorem fallback : checkGen 3504930 454 = true := check_of_cover (by decide) level3504930
#print axioms fallback
end Q3504930
namespace Q3573570
abbrev gs := gensFor 3573570 455 3573570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3573570 gs 1 := initial_cover _ _
theorem level2 : Covers 3573570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3573570 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3573570 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 3573570 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level16170 : Covers 3573570 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level210210 : Covers 3573570 gs 210210 :=
  enlarge_seeds (n:=13) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) step16170
theorem level3573570 : Covers 3573570 gs 3573570 :=
  enlarge_seeds (n:=17) (ws:=words210210) level210210 ok (by decide) (by decide) (by decide) step210210
theorem fallback : checkGen 3573570 455 = true := check_of_cover (by decide) level3573570
#print axioms fallback
end Q3573570
namespace Q3612840
abbrev gs := gensFor 3612840 455 3612840
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3612840 gs 1 := initial_cover _ _
theorem level8 : Covers 3612840 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 3612840 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 3612840 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 3612840 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 3612840 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level157080 : Covers 3612840 gs 157080 :=
  enlarge_seeds (n:=17) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level3612840 : Covers 3612840 gs 3612840 :=
  enlarge_seeds (n:=23) (ws:=words157080) level157080 ok (by decide) (by decide) (by decide) step157080
theorem fallback : checkGen 3612840 455 = true := check_of_cover (by decide) level3612840
#print axioms fallback
end Q3612840
namespace Q3598980
abbrev gs := gensFor 3598980 455 3598980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3598980 gs 1 := initial_cover _ _
theorem level4 : Covers 3598980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3598980 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3598980 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3598980 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 3598980 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level87780 : Covers 3598980 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level3598980 : Covers 3598980 gs 3598980 :=
  enlarge_seeds (n:=41) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) step87780
theorem fallback : checkGen 3598980 455 = true := check_of_cover (by decide) level3598980
#print axioms fallback
end Q3598980
namespace Q3559710
abbrev gs := gensFor 3559710 455 3559710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3559710 gs 1 := initial_cover _ _
theorem level2 : Covers 3559710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3559710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3559710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3559710 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3559710 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 3559710 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3559710 : Covers 3559710 gs 3559710 :=
  enlarge_seeds (n:=67) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 3559710 455 = true := check_of_cover (by decide) level3559710
#print axioms fallback
end Q3559710
namespace Q3579030
abbrev gs := gensFor 3579030 455 3579030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3579030 gs 1 := initial_cover _ _
theorem level2 : Covers 3579030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 3579030 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 3579030 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 3579030 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level8190 : Covers 3579030 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level155610 : Covers 3579030 gs 155610 :=
  enlarge_seeds (n:=19) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) step8190
theorem level3579030 : Covers 3579030 gs 3579030 :=
  enlarge_seeds (n:=23) (ws:=words155610) level155610 ok (by decide) (by decide) (by decide) step155610
theorem fallback : checkGen 3579030 455 = true := check_of_cover (by decide) level3579030
#print axioms fallback
end Q3579030
namespace Q3594990
abbrev gs := gensFor 3594990 455 3594990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3594990 gs 1 := initial_cover _ _
theorem level2 : Covers 3594990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3594990 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3594990 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3594990 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 3594990 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level67830 : Covers 3594990 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level3594990 : Covers 3594990 gs 3594990 :=
  enlarge_seeds (n:=53) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) step67830
theorem fallback : checkGen 3594990 455 = true := check_of_cover (by decide) level3594990
#print axioms fallback
end Q3594990
namespace Q3587010
abbrev gs := gensFor 3587010 455 3587010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3587010 gs 1 := initial_cover _ _
theorem level2 : Covers 3587010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3587010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3587010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3587010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3990 : Covers 3587010 gs 3990 :=
  enlarge_seeds (n:=19) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level115710 : Covers 3587010 gs 115710 :=
  enlarge_seeds (n:=29) (ws:=words3990) level3990 ok (by decide) (by decide) (by decide) step3990
theorem level3587010 : Covers 3587010 gs 3587010 :=
  enlarge_seeds (n:=31) (ws:=words115710) level115710 ok (by decide) (by decide) (by decide) step115710
theorem fallback : checkGen 3587010 455 = true := check_of_cover (by decide) level3587010
#print axioms fallback
end Q3587010
namespace Q3663660
abbrev gs := gensFor 3663660 456 3663660
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3663660 gs 1 := initial_cover _ _
theorem level4 : Covers 3663660 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3663660 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3663660 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3663660 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 3663660 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 3663660 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level3663660 : Covers 3663660 gs 3663660 :=
  enlarge_seeds (n:=61) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 3663660 456 = true := check_of_cover (by decide) level3663660
#print axioms fallback
end Q3663660
namespace Q3652110
abbrev gs := gensFor 3652110 456 3652110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3652110 gs 1 := initial_cover _ _
theorem level2 : Covers 3652110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 3652110 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 3652110 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 3652110 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 3652110 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level117810 : Covers 3652110 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level3652110 : Covers 3652110 gs 3652110 :=
  enlarge_seeds (n:=31) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) step117810
theorem fallback : checkGen 3652110 456 = true := check_of_cover (by decide) level3652110
#print axioms fallback
end Q3652110
namespace Q3642870
abbrev gs := gensFor 3642870 456 3642870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3642870 gs 1 := initial_cover _ _
theorem level2 : Covers 3642870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3642870 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3642870 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3642870 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3642870 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 3642870 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3642870 : Covers 3642870 gs 3642870 :=
  enlarge_seeds (n:=83) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 3642870 456 = true := check_of_cover (by decide) level3642870
#print axioms fallback
end Q3642870
namespace Q3666390
abbrev gs := gensFor 3666390 456 3666390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3666390 gs 1 := initial_cover _ _
theorem level2 : Covers 3666390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3666390 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3666390 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3666390 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3666390 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 3666390 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3666390 : Covers 3666390 gs 3666390 :=
  enlarge_seeds (n:=79) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 3666390 456 = true := check_of_cover (by decide) level3666390
#print axioms fallback
end Q3666390
namespace Q3641820
abbrev gs := gensFor 3641820 456 3641820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3641820 gs 1 := initial_cover _ _
theorem level4 : Covers 3641820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3641820 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3641820 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3641820 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 3641820 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level125580 : Covers 3641820 gs 125580 :=
  enlarge_seeds (n:=23) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level3641820 : Covers 3641820 gs 3641820 :=
  enlarge_seeds (n:=29) (ws:=words125580) level125580 ok (by decide) (by decide) (by decide) step125580
theorem fallback : checkGen 3641820 456 = true := check_of_cover (by decide) level3641820
#print axioms fallback
end Q3641820
namespace Q3639090
abbrev gs := gensFor 3639090 456 3639090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3639090 gs 1 := initial_cover _ _
theorem level2 : Covers 3639090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3639090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3639090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3639090 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3639090 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level84630 : Covers 3639090 gs 84630 :=
  enlarge_seeds (n:=31) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3639090 : Covers 3639090 gs 3639090 :=
  enlarge_seeds (n:=43) (ws:=words84630) level84630 ok (by decide) (by decide) (by decide) step84630
theorem fallback : checkGen 3639090 456 = true := check_of_cover (by decide) level3639090
#print axioms fallback
end Q3639090
namespace Q3723720
abbrev gs := gensFor 3723720 457 3723720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3723720 gs 1 := initial_cover _ _
theorem level8 : Covers 3723720 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 3723720 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 3723720 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 3723720 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 3723720 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level120120 : Covers 3723720 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level3723720 : Covers 3723720 gs 3723720 :=
  enlarge_seeds (n:=31) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) step120120
theorem fallback : checkGen 3723720 457 = true := check_of_cover (by decide) level3723720
#print axioms fallback
end Q3723720
namespace Q3693690
abbrev gs := gensFor 3693690 457 3693690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3693690 gs 1 := initial_cover _ _
theorem level2 : Covers 3693690 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 3693690 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 3693690 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 3693690 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 3693690 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 3693690 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level3693690 : Covers 3693690 gs 3693690 :=
  enlarge_seeds (n:=41) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 3693690 457 = true := check_of_cover (by decide) level3693690
#print axioms fallback
end Q3693690
namespace Q3730650
abbrev gs := gensFor 3730650 457 3730650
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3730650 gs 1 := initial_cover _ _
theorem level2 : Covers 3730650 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3730650 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 3730650 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 3730650 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 3730650 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level196350 : Covers 3730650 gs 196350 :=
  enlarge_seeds (n:=17) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem level3730650 : Covers 3730650 gs 3730650 :=
  enlarge_seeds (n:=19) (ws:=words196350) level196350 ok (by decide) (by decide) (by decide) step196350
theorem fallback : checkGen 3730650 457 = true := check_of_cover (by decide) level3730650
#print axioms fallback
end Q3730650
namespace Q3691380
abbrev gs := gensFor 3691380 457 3691380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3691380 gs 1 := initial_cover _ _
theorem level4 : Covers 3691380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3691380 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3691380 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3691380 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 3691380 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level78540 : Covers 3691380 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level3691380 : Covers 3691380 gs 3691380 :=
  enlarge_seeds (n:=47) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) step78540
theorem fallback : checkGen 3691380 457 = true := check_of_cover (by decide) level3691380
#print axioms fallback
end Q3691380
namespace Q3675210
abbrev gs := gensFor 3675210 457 3675210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3675210 gs 1 := initial_cover _ _
theorem level2 : Covers 3675210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3675210 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3675210 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3675210 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3675210 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level85470 : Covers 3675210 gs 85470 :=
  enlarge_seeds (n:=37) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3675210 : Covers 3675210 gs 3675210 :=
  enlarge_seeds (n:=43) (ws:=words85470) level85470 ok (by decide) (by decide) (by decide) step85470
theorem fallback : checkGen 3675210 457 = true := check_of_cover (by decide) level3675210
#print axioms fallback
end Q3675210
namespace Q3682770
abbrev gs := gensFor 3682770 457 3682770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3682770 gs 1 := initial_cover _ _
theorem level2 : Covers 3682770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3682770 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3682770 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3682770 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3682770 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 3682770 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3682770 : Covers 3682770 gs 3682770 :=
  enlarge_seeds (n:=71) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 3682770 457 = true := check_of_cover (by decide) level3682770
#print axioms fallback
end Q3682770
namespace Q3704610
abbrev gs := gensFor 3704610 457 3704610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3704610 gs 1 := initial_cover _ _
theorem level2 : Covers 3704610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3704610 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3704610 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3704610 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3704610 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level62790 : Covers 3704610 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3704610 : Covers 3704610 gs 3704610 :=
  enlarge_seeds (n:=59) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) step62790
theorem fallback : checkGen 3704610 457 = true := check_of_cover (by decide) level3704610
#print axioms fallback
end Q3704610
namespace Q3720990
abbrev gs := gensFor 3720990 457 3720990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3720990 gs 1 := initial_cover _ _
theorem level2 : Covers 3720990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3720990 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3720990 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3720990 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3720990 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level79170 : Covers 3720990 gs 79170 :=
  enlarge_seeds (n:=29) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3720990 : Covers 3720990 gs 3720990 :=
  enlarge_seeds (n:=47) (ws:=words79170) level79170 ok (by decide) (by decide) (by decide) step79170
theorem fallback : checkGen 3720990 457 = true := check_of_cover (by decide) level3720990
#print axioms fallback
end Q3720990
namespace Q3774540
abbrev gs := gensFor 3774540 458 3774540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3774540 gs 1 := initial_cover _ _
theorem level4 : Covers 3774540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3774540 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3774540 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3774540 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 3774540 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level87780 : Covers 3774540 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level3774540 : Covers 3774540 gs 3774540 :=
  enlarge_seeds (n:=43) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) step87780
theorem fallback : checkGen 3774540 458 = true := check_of_cover (by decide) level3774540
#print axioms fallback
end Q3774540
namespace Q3772230
abbrev gs := gensFor 3772230 458 3772230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3772230 gs 1 := initial_cover _ _
theorem level2 : Covers 3772230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3772230 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3772230 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3772230 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3772230 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 3772230 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3772230 : Covers 3772230 gs 3772230 :=
  enlarge_seeds (n:=71) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 3772230 458 = true := check_of_cover (by decide) level3772230
#print axioms fallback
end Q3772230
namespace Q3795330
abbrev gs := gensFor 3795330 458 3795330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3795330 gs 1 := initial_cover _ _
theorem level2 : Covers 3795330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3795330 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3795330 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3795330 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3795330 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level71610 : Covers 3795330 gs 71610 :=
  enlarge_seeds (n:=31) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3795330 : Covers 3795330 gs 3795330 :=
  enlarge_seeds (n:=53) (ws:=words71610) level71610 ok (by decide) (by decide) (by decide) step71610
theorem fallback : checkGen 3795330 458 = true := check_of_cover (by decide) level3795330
#print axioms fallback
end Q3795330
namespace Q3786510
abbrev gs := gensFor 3786510 458 3786510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3786510 gs 1 := initial_cover _ _
theorem level2 : Covers 3786510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3786510 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3786510 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3786510 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3786510 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 3786510 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3786510 : Covers 3786510 gs 3786510 :=
  enlarge_seeds (n:=73) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 3786510 458 = true := check_of_cover (by decide) level3786510
#print axioms fallback
end Q3786510
namespace Q3762570
abbrev gs := gensFor 3762570 458 3762570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3762570 gs 1 := initial_cover _ _
theorem level2 : Covers 3762570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3762570 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3762570 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3762570 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3990 : Covers 3762570 gs 3990 :=
  enlarge_seeds (n:=19) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level91770 : Covers 3762570 gs 91770 :=
  enlarge_seeds (n:=23) (ws:=words3990) level3990 ok (by decide) (by decide) (by decide) step3990
theorem level3762570 : Covers 3762570 gs 3762570 :=
  enlarge_seeds (n:=41) (ws:=words91770) level91770 ok (by decide) (by decide) (by decide) step91770
theorem fallback : checkGen 3762570 458 = true := check_of_cover (by decide) level3762570
#print axioms fallback
end Q3762570
namespace Q3749460
abbrev gs := gensFor 3749460 458 3749460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3749460 gs 1 := initial_cover _ _
theorem level4 : Covers 3749460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3749460 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3749460 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level660 : Covers 3749460 gs 660 :=
  enlarge_seeds (n:=11) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level8580 : Covers 3749460 gs 8580 :=
  enlarge_seeds (n:=13) (ws:=words660) level660 ok (by decide) (by decide) (by decide) step660
theorem level163020 : Covers 3749460 gs 163020 :=
  enlarge_seeds (n:=19) (ws:=words8580) level8580 ok (by decide) (by decide) (by decide) step8580
theorem level3749460 : Covers 3749460 gs 3749460 :=
  enlarge_seeds (n:=23) (ws:=words163020) level163020 ok (by decide) (by decide) (by decide) step163020
theorem fallback : checkGen 3749460 458 = true := check_of_cover (by decide) level3749460
#print axioms fallback
end Q3749460
namespace Q3813810
abbrev gs := gensFor 3813810 459 3813810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3813810 gs 1 := initial_cover _ _
theorem level2 : Covers 3813810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3813810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3813810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3813810 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3813810 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 3813810 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3813810 : Covers 3813810 gs 3813810 :=
  enlarge_seeds (n:=127) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 3813810 459 = true := check_of_cover (by decide) level3813810
#print axioms fallback
end Q3813810
namespace Q3809190
abbrev gs := gensFor 3809190 459 3809190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3809190 gs 1 := initial_cover _ _
theorem level2 : Covers 3809190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3809190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3809190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3809190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3809190 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 3809190 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3809190 : Covers 3809190 gs 3809190 :=
  enlarge_seeds (n:=97) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 3809190 459 = true := check_of_cover (by decide) level3809190
#print axioms fallback
end Q3809190
namespace Q3818430
abbrev gs := gensFor 3818430 459 3818430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3818430 gs 1 := initial_cover _ _
theorem level2 : Covers 3818430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 3818430 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 3818430 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 3818430 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 3818430 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level131670 : Covers 3818430 gs 131670 :=
  enlarge_seeds (n:=19) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level3818430 : Covers 3818430 gs 3818430 :=
  enlarge_seeds (n:=29) (ws:=words131670) level131670 ok (by decide) (by decide) (by decide) step131670
theorem fallback : checkGen 3818430 459 = true := check_of_cover (by decide) level3818430
#print axioms fallback
end Q3818430
namespace Q3805620
abbrev gs := gensFor 3805620 459 3805620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3805620 gs 1 := initial_cover _ _
theorem level4 : Covers 3805620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3805620 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3805620 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3805620 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 3805620 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level92820 : Covers 3805620 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level3805620 : Covers 3805620 gs 3805620 :=
  enlarge_seeds (n:=41) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) step92820
theorem fallback : checkGen 3805620 459 = true := check_of_cover (by decide) level3805620
#print axioms fallback
end Q3805620
namespace Q3852030
abbrev gs := gensFor 3852030 459 3852030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3852030 gs 1 := initial_cover _ _
theorem level2 : Covers 3852030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3852030 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3852030 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3852030 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3852030 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 3852030 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3852030 : Covers 3852030 gs 3852030 :=
  enlarge_seeds (n:=83) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 3852030 459 = true := check_of_cover (by decide) level3852030
#print axioms fallback
end Q3852030
namespace Q3838380
abbrev gs := gensFor 3838380 459 3838380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3838380 gs 1 := initial_cover _ _
theorem level4 : Covers 3838380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3838380 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3838380 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3838380 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 3838380 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level103740 : Covers 3838380 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level3838380 : Covers 3838380 gs 3838380 :=
  enlarge_seeds (n:=37) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) step103740
theorem fallback : checkGen 3838380 459 = true := check_of_cover (by decide) level3838380
#print axioms fallback
end Q3838380
namespace Q3830190
abbrev gs := gensFor 3830190 459 3830190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3830190 gs 1 := initial_cover _ _
theorem level2 : Covers 3830190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3830190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3830190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3830190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3830190 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level62790 : Covers 3830190 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3830190 : Covers 3830190 gs 3830190 :=
  enlarge_seeds (n:=61) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) step62790
theorem fallback : checkGen 3830190 459 = true := check_of_cover (by decide) level3830190
#print axioms fallback
end Q3830190
namespace Q3859170
abbrev gs := gensFor 3859170 459 3859170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3859170 gs 1 := initial_cover _ _
theorem level2 : Covers 3859170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3859170 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3859170 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3859170 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 3859170 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level82110 : Covers 3859170 gs 82110 :=
  enlarge_seeds (n:=23) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level3859170 : Covers 3859170 gs 3859170 :=
  enlarge_seeds (n:=47) (ws:=words82110) level82110 ok (by decide) (by decide) (by decide) step82110
theorem fallback : checkGen 3859170 459 = true := check_of_cover (by decide) level3859170
#print axioms fallback
end Q3859170
namespace Q3873870
abbrev gs := gensFor 3873870 460 3873870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3873870 gs 1 := initial_cover _ _
theorem level2 : Covers 3873870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 3873870 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 3873870 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 3873870 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 3873870 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 3873870 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level3873870 : Covers 3873870 gs 3873870 :=
  enlarge_seeds (n:=43) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 3873870 460 = true := check_of_cover (by decide) level3873870
#print axioms fallback
end Q3873870
namespace Q3906210
abbrev gs := gensFor 3906210 460 3906210
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3906210 gs 1 := initial_cover _ _
theorem level2 : Covers 3906210 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3906210 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3906210 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3906210 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3906210 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 3906210 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3906210 : Covers 3906210 gs 3906210 :=
  enlarge_seeds (n:=89) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 3906210 460 = true := check_of_cover (by decide) level3906210
#print axioms fallback
end Q3906210
namespace Q3878490
abbrev gs := gensFor 3878490 460 3878490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3878490 gs 1 := initial_cover _ _
theorem level2 : Covers 3878490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3878490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3878490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3878490 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3878490 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 3878490 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3878490 : Covers 3878490 gs 3878490 :=
  enlarge_seeds (n:=73) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 3878490 460 = true := check_of_cover (by decide) level3878490
#print axioms fallback
end Q3878490
namespace Q3892980
abbrev gs := gensFor 3892980 460 3892980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3892980 gs 1 := initial_cover _ _
theorem level4 : Covers 3892980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3892980 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3892980 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3892980 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 3892980 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level125580 : Covers 3892980 gs 125580 :=
  enlarge_seeds (n:=23) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level3892980 : Covers 3892980 gs 3892980 :=
  enlarge_seeds (n:=31) (ws:=words125580) level125580 ok (by decide) (by decide) (by decide) step125580
theorem fallback : checkGen 3892980 460 = true := check_of_cover (by decide) level3892980
#print axioms fallback
end Q3892980
namespace Q3879876
abbrev gs := gensFor 3879876 460 3879876
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3879876 gs 1 := initial_cover _ _
theorem level4 : Covers 3879876 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3879876 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level84 : Covers 3879876 gs 84 :=
  enlarge_seeds (n:=7) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level924 : Covers 3879876 gs 924 :=
  enlarge_seeds (n:=11) (ws:=words84) level84 ok (by decide) (by decide) (by decide) step84
theorem level12012 : Covers 3879876 gs 12012 :=
  enlarge_seeds (n:=13) (ws:=words924) level924 ok (by decide) (by decide) (by decide) step924
theorem level204204 : Covers 3879876 gs 204204 :=
  enlarge_seeds (n:=17) (ws:=words12012) level12012 ok (by decide) (by decide) (by decide) step12012
theorem level3879876 : Covers 3879876 gs 3879876 :=
  enlarge_seeds (n:=19) (ws:=words204204) level204204 ok (by decide) (by decide) (by decide) step204204
theorem fallback : checkGen 3879876 460 = true := check_of_cover (by decide) level3879876
#print axioms fallback
end Q3879876
namespace Q3933930
abbrev gs := gensFor 3933930 461 3933930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3933930 gs 1 := initial_cover _ _
theorem level2 : Covers 3933930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3933930 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3933930 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3933930 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3933930 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 3933930 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3933930 : Covers 3933930 gs 3933930 :=
  enlarge_seeds (n:=131) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 3933930 461 = true := check_of_cover (by decide) level3933930
#print axioms fallback
end Q3933930
namespace Q3966270
abbrev gs := gensFor 3966270 461 3966270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3966270 gs 1 := initial_cover _ _
theorem level2 : Covers 3966270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3966270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3966270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3966270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3966270 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 3966270 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3966270 : Covers 3966270 gs 3966270 :=
  enlarge_seeds (n:=101) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 3966270 461 = true := check_of_cover (by decide) level3966270
#print axioms fallback
end Q3966270
namespace Q3931620
abbrev gs := gensFor 3931620 461 3931620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3931620 gs 1 := initial_cover _ _
theorem level4 : Covers 3931620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3931620 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3931620 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3931620 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 3931620 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level106260 : Covers 3931620 gs 106260 :=
  enlarge_seeds (n:=23) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level3931620 : Covers 3931620 gs 3931620 :=
  enlarge_seeds (n:=37) (ws:=words106260) level106260 ok (by decide) (by decide) (by decide) step106260
theorem fallback : checkGen 3931620 461 = true := check_of_cover (by decide) level3931620
#print axioms fallback
end Q3931620
namespace Q3952410
abbrev gs := gensFor 3952410 461 3952410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3952410 gs 1 := initial_cover _ _
theorem level2 : Covers 3952410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3952410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3952410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3952410 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3952410 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level66990 : Covers 3952410 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3952410 : Covers 3952410 gs 3952410 :=
  enlarge_seeds (n:=59) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) step66990
theorem fallback : checkGen 3952410 461 = true := check_of_cover (by decide) level3952410
#print axioms fallback
end Q3952410
namespace Q3991260
abbrev gs := gensFor 3991260 461 3991260
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3991260 gs 1 := initial_cover _ _
theorem level4 : Covers 3991260 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3991260 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3991260 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3991260 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 3991260 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level92820 : Covers 3991260 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level3991260 : Covers 3991260 gs 3991260 :=
  enlarge_seeds (n:=43) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) step92820
theorem fallback : checkGen 3991260 461 = true := check_of_cover (by decide) level3991260
#print axioms fallback
end Q3991260
namespace Q3977610
abbrev gs := gensFor 3977610 461 3977610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3977610 gs 1 := initial_cover _ _
theorem level2 : Covers 3977610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3977610 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3977610 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3977610 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3977610 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level84630 : Covers 3977610 gs 84630 :=
  enlarge_seeds (n:=31) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3977610 : Covers 3977610 gs 3977610 :=
  enlarge_seeds (n:=47) (ws:=words84630) level84630 ok (by decide) (by decide) (by decide) step84630
theorem fallback : checkGen 3977610 461 = true := check_of_cover (by decide) level3977610
#print axioms fallback
end Q3977610
namespace Q3934140
abbrev gs := gensFor 3934140 461 3934140
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3934140 gs 1 := initial_cover _ _
theorem level4 : Covers 3934140 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3934140 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3934140 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3934140 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level7140 : Covers 3934140 gs 7140 :=
  enlarge_seeds (n:=17) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level135660 : Covers 3934140 gs 135660 :=
  enlarge_seeds (n:=19) (ws:=words7140) level7140 ok (by decide) (by decide) (by decide) step7140
theorem level3934140 : Covers 3934140 gs 3934140 :=
  enlarge_seeds (n:=29) (ws:=words135660) level135660 ok (by decide) (by decide) (by decide) step135660
theorem fallback : checkGen 3934140 461 = true := check_of_cover (by decide) level3934140
#print axioms fallback
end Q3934140
namespace Q3993990
abbrev gs := gensFor 3993990 462 3993990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3993990 gs 1 := initial_cover _ _
theorem level2 : Covers 3993990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3993990 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3993990 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 3993990 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level16170 : Covers 3993990 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level210210 : Covers 3993990 gs 210210 :=
  enlarge_seeds (n:=13) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) step16170
theorem level3993990 : Covers 3993990 gs 3993990 :=
  enlarge_seeds (n:=19) (ws:=words210210) level210210 ok (by decide) (by decide) (by decide) step210210
theorem fallback : checkGen 3993990 462 = true := check_of_cover (by decide) level3993990
#print axioms fallback
end Q3993990
namespace Q4024020
abbrev gs := gensFor 4024020 462 4024020
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4024020 gs 1 := initial_cover _ _
theorem level4 : Covers 4024020 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4024020 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4024020 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4024020 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4024020 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 4024020 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4024020 : Covers 4024020 gs 4024020 :=
  enlarge_seeds (n:=67) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 4024020 462 = true := check_of_cover (by decide) level4024020
#print axioms fallback
end Q4024020
namespace Q4044810
abbrev gs := gensFor 4044810 462 4044810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4044810 gs 1 := initial_cover _ _
theorem level2 : Covers 4044810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4044810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4044810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4044810 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4044810 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 4044810 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4044810 : Covers 4044810 gs 4044810 :=
  enlarge_seeds (n:=103) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 4044810 462 = true := check_of_cover (by decide) level4044810
#print axioms fallback
end Q4044810
namespace Q4037880
abbrev gs := gensFor 4037880 462 4037880
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4037880 gs 1 := initial_cover _ _
theorem level8 : Covers 4037880 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 4037880 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 4037880 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 4037880 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 4037880 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level175560 : Covers 4037880 gs 175560 :=
  enlarge_seeds (n:=19) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level4037880 : Covers 4037880 gs 4037880 :=
  enlarge_seeds (n:=23) (ws:=words175560) level175560 ok (by decide) (by decide) (by decide) step175560
theorem fallback : checkGen 4037880 462 = true := check_of_cover (by decide) level4037880
#print axioms fallback
end Q4037880
namespace Q4017090
abbrev gs := gensFor 4017090 462 4017090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4017090 gs 1 := initial_cover _ _
theorem level2 : Covers 4017090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4017090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4017090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4017090 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4017090 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level85470 : Covers 4017090 gs 85470 :=
  enlarge_seeds (n:=37) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4017090 : Covers 4017090 gs 4017090 :=
  enlarge_seeds (n:=47) (ws:=words85470) level85470 ok (by decide) (by decide) (by decide) step85470
theorem fallback : checkGen 4017090 462 = true := check_of_cover (by decide) level4017090
#print axioms fallback
end Q4017090
namespace Q4037670
abbrev gs := gensFor 4037670 462 4037670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4037670 gs 1 := initial_cover _ _
theorem level2 : Covers 4037670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4037670 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4037670 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4037670 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level8190 : Covers 4037670 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level139230 : Covers 4037670 gs 139230 :=
  enlarge_seeds (n:=17) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) step8190
theorem level4037670 : Covers 4037670 gs 4037670 :=
  enlarge_seeds (n:=29) (ws:=words139230) level139230 ok (by decide) (by decide) (by decide) step139230
theorem fallback : checkGen 4037670 462 = true := check_of_cover (by decide) level4037670
#print axioms fallback
end Q4037670
namespace Q4084080
abbrev gs := gensFor 4084080 463 4084080
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4084080 gs 1 := initial_cover _ _
theorem level16 : Covers 4084080 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 4084080 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 4084080 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 4084080 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level18480 : Covers 4084080 gs 18480 :=
  enlarge_seeds (n:=11) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level240240 : Covers 4084080 gs 240240 :=
  enlarge_seeds (n:=13) (ws:=words18480) level18480 ok (by decide) (by decide) (by decide) step18480
theorem level4084080 : Covers 4084080 gs 4084080 :=
  enlarge_seeds (n:=17) (ws:=words240240) level240240 ok (by decide) (by decide) (by decide) step240240
theorem fallback : checkGen 4084080 463 = true := check_of_cover (by decide) level4084080
#print axioms fallback
end Q4084080
namespace Q4114110
abbrev gs := gensFor 4114110 463 4114110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4114110 gs 1 := initial_cover _ _
theorem level2 : Covers 4114110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4114110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4114110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4114110 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4114110 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 4114110 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4114110 : Covers 4114110 gs 4114110 :=
  enlarge_seeds (n:=137) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 4114110 463 = true := check_of_cover (by decide) level4114110
#print axioms fallback
end Q4114110
namespace Q4081770
abbrev gs := gensFor 4081770 463 4081770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4081770 gs 1 := initial_cover _ _
theorem level2 : Covers 4081770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4081770 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4081770 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 4081770 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 4081770 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level131670 : Covers 4081770 gs 131670 :=
  enlarge_seeds (n:=19) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level4081770 : Covers 4081770 gs 4081770 :=
  enlarge_seeds (n:=31) (ws:=words131670) level131670 ok (by decide) (by decide) (by decide) step131670
theorem fallback : checkGen 4081770 463 = true := check_of_cover (by decide) level4081770
#print axioms fallback
end Q4081770
namespace Q4086390
abbrev gs := gensFor 4086390 463 4086390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4086390 gs 1 := initial_cover _ _
theorem level2 : Covers 4086390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4086390 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4086390 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4086390 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4086390 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level66990 : Covers 4086390 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4086390 : Covers 4086390 gs 4086390 :=
  enlarge_seeds (n:=61) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) step66990
theorem fallback : checkGen 4086390 463 = true := check_of_cover (by decide) level4086390
#print axioms fallback
end Q4086390
namespace Q4072530
abbrev gs := gensFor 4072530 463 4072530
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4072530 gs 1 := initial_cover _ _
theorem level2 : Covers 4072530 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4072530 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4072530 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4072530 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4072530 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level94710 : Covers 4072530 gs 94710 :=
  enlarge_seeds (n:=41) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4072530 : Covers 4072530 gs 4072530 :=
  enlarge_seeds (n:=43) (ws:=words94710) level94710 ok (by decide) (by decide) (by decide) step94710
theorem fallback : checkGen 4072530 463 = true := check_of_cover (by decide) level4072530
#print axioms fallback
end Q4072530
namespace Q4097730
abbrev gs := gensFor 4097730 463 4097730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4097730 gs 1 := initial_cover _ _
theorem level2 : Covers 4097730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4097730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4097730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4097730 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 4097730 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 4097730 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level4097730 : Covers 4097730 gs 4097730 :=
  enlarge_seeds (n:=79) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 4097730 463 = true := check_of_cover (by decide) level4097730
#print axioms fallback
end Q4097730
namespace Q4144140
abbrev gs := gensFor 4144140 464 4144140
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4144140 gs 1 := initial_cover _ _
theorem level4 : Covers 4144140 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 4144140 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 4144140 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 4144140 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level13860 : Covers 4144140 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level180180 : Covers 4144140 gs 180180 :=
  enlarge_seeds (n:=13) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) step13860
theorem level4144140 : Covers 4144140 gs 4144140 :=
  enlarge_seeds (n:=23) (ws:=words180180) level180180 ok (by decide) (by decide) (by decide) step180180
theorem fallback : checkGen 4144140 464 = true := check_of_cover (by decide) level4144140
#print axioms fallback
end Q4144140
namespace Q4174170
abbrev gs := gensFor 4174170 464 4174170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4174170 gs 1 := initial_cover _ _
theorem level2 : Covers 4174170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4174170 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4174170 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4174170 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 4174170 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 4174170 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level4174170 : Covers 4174170 gs 4174170 :=
  enlarge_seeds (n:=139) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 4174170 464 = true := check_of_cover (by decide) level4174170
#print axioms fallback
end Q4174170
namespace Q4162620
abbrev gs := gensFor 4162620 464 4162620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4162620 gs 1 := initial_cover _ _
theorem level4 : Covers 4162620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4162620 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4162620 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4162620 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4162620 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level78540 : Covers 4162620 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4162620 : Covers 4162620 gs 4162620 :=
  enlarge_seeds (n:=53) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) step78540
theorem fallback : checkGen 4162620 464 = true := check_of_cover (by decide) level4162620
#print axioms fallback
end Q4162620
namespace Q4125660
abbrev gs := gensFor 4125660 464 4125660
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4125660 gs 1 := initial_cover _ _
theorem level4 : Covers 4125660 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4125660 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4125660 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4125660 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4125660 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level87780 : Covers 4125660 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4125660 : Covers 4125660 gs 4125660 :=
  enlarge_seeds (n:=47) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) step87780
theorem fallback : checkGen 4125660 464 = true := check_of_cover (by decide) level4125660
#print axioms fallback
end Q4125660
namespace Q4153380
abbrev gs := gensFor 4153380 464 4153380
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4153380 gs 1 := initial_cover _ _
theorem level4 : Covers 4153380 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 4153380 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 4153380 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 4153380 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 4153380 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level133980 : Covers 4153380 gs 133980 :=
  enlarge_seeds (n:=29) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level4153380 : Covers 4153380 gs 4153380 :=
  enlarge_seeds (n:=31) (ws:=words133980) level133980 ok (by decide) (by decide) (by decide) step133980
theorem fallback : checkGen 4153380 464 = true := check_of_cover (by decide) level4153380
#print axioms fallback
end Q4153380
namespace Q4130490
abbrev gs := gensFor 4130490 464 4130490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4130490 gs 1 := initial_cover _ _
theorem level2 : Covers 4130490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 4130490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 4130490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 4130490 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 4130490 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 4130490 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level4130490 : Covers 4130490 gs 4130490 :=
  enlarge_seeds (n:=89) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 4130490 464 = true := check_of_cover (by decide) level4130490
#print axioms fallback
end Q4130490
namespace Q4157010
abbrev gs := gensFor 4157010 464 4157010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 4157010 gs 1 := initial_cover _ _
theorem level2 : Covers 4157010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 4157010 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 4157010 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level990 : Covers 4157010 gs 990 :=
  enlarge_seeds (n:=11) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level12870 : Covers 4157010 gs 12870 :=
  enlarge_seeds (n:=13) (ws:=words990) level990 ok (by decide) (by decide) (by decide) step990
theorem level218790 : Covers 4157010 gs 218790 :=
  enlarge_seeds (n:=17) (ws:=words12870) level12870 ok (by decide) (by decide) (by decide) step12870
theorem level4157010 : Covers 4157010 gs 4157010 :=
  enlarge_seeds (n:=19) (ws:=words218790) level218790 ok (by decide) (by decide) (by decide) step218790
theorem fallback : checkGen 4157010 464 = true := check_of_cover (by decide) level4157010
#print axioms fallback
end Q4157010
end FM06.Lower.C6
namespace FM06.LowerSum6_447
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 447 = (881198909585618517235175087222819661491991915677945014251361684153685261998013357425763002402142643131178946077657417069592965252345838040001971076776104406400144859903520745683248777038917191364561/194580403055725785494765972620540434517743054318702824699989719539047672430335267285462377681751522944867351841172175542040405933760349728403743374273215730326397541966182778865844443280000000000000 : Rat) := by
  rw [ces_terms_cap 447 700 (by decide), primes_eq, entries_eq]
  exact s_0_448
end FM06.LowerSum6_447
namespace FM06.Lower.C6.N447
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 447 = base := by
  unfold coreData; simp only [show 447<NP by decide,ite_true,FM06.LowerSum6_447.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3145728≤q) (hi : q<3164205) :
    sumDiv q (wList anchor) 0 ≤ 1132776216084 ∨ Ankeny.Checker.checkGen q 447=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1132776216084) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3148530.fallback
    · exact Q3148530.fallback
    · exact Q3164070.fallback
    · exact Q3164070.fallback
    · exact Q3164070.fallback
    · exact Q3148530.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N447
namespace FM06.LowerSum6_448
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 448 = (902791645967187271655697951827270263778221649818122110519343796567794314427007137845976812041676070926243788993710791454985038423154723244010002214024436299188089672800173510739063278094876024953822339/199250332729063204346640355963433404946168887622351692492789472807984816568663313700313474746113559495544168285360307755049375676170598121885433215255772907854231082973371165558624709918720000000000000 : Rat) := by
  rw [ces_terms_cap 448 700 (by decide), primes_eq, entries_eq]
  exact s_0_449
end FM06.LowerSum6_448
namespace FM06.Lower.C6.N448
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 448 = base := by
  unfold coreData; simp only [show 448<NP by decide,ite_true,FM06.LowerSum6_448.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3164205≤q) (hi : q<3217143) :
    sumDiv q (wList anchor) 0 ≤ 1134833099531 ∨ Ankeny.Checker.checkGen q 448=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1134833099531) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3183180.fallback
    · exact Q3213210.fallback
    · exact Q3203970.fallback
    · exact Q3183180.fallback
    · exact Q3203970.fallback
    · exact Q3213210.fallback
    · exact Q3202290.fallback
    · exact Q3215940.fallback
    · exact Q3202290.fallback
    · exact Q3215940.fallback
    · exact Q3183180.fallback
    · exact Q3213210.fallback
    · exact Q3188010.fallback
    · exact Q3202290.fallback
    · exact Q3209430.fallback
    · exact Q3209430.fallback
    · exact Q3188010.fallback
    · exact Q3215940.fallback
    · exact Q3188010.fallback
    · exact Q3203970.fallback
    · exact Q3209430.fallback
    · exact Q3183180.fallback
    · exact Q3202290.fallback
    · exact Q3215940.fallback
    · exact Q3209430.fallback
    · exact Q3202290.fallback
    · exact Q3215940.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N448
namespace FM06.LowerSum6_449
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 449 = (3168374221092139083956899550882088736952188458262523402672537193440981704084154198767309187701670404646610611782272616744030825219694345877022966927619704737029709690586224388610145319972964298357086237/698932807776167021497199373652981240787733051112780546322363072584259239369764280089380860632851470417963527813490454547009138114067176224426246200389390903332419970742528541686113240261760000000000000 : Rat) := by
  rw [ces_terms_cap 449 700 (by decide), primes_eq, entries_eq]
  exact s_0_450
end FM06.LowerSum6_449
namespace FM06.Lower.C6.N449
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 449 = base := by
  unfold coreData; simp only [show 449<NP by decide,ite_true,FM06.LowerSum6_449.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3217143≤q) (hi : q<3270963) :
    sumDiv q (wList anchor) 0 ≤ 1136939687651 ∨ Ankeny.Checker.checkGen q 449=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1136939687651) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3220140.fallback
    · exact Q3259410.fallback
    · exact Q3247860.fallback
    · exact Q3240930.fallback
    · exact Q3247860.fallback
    · exact Q3220140.fallback
    · exact Q3240930.fallback
    · exact Q3259410.fallback
    · exact Q3245970.fallback
    · exact Q3245970.fallback
    · exact Q3220140.fallback
    · exact Q3259410.fallback
    · exact Q3247860.fallback
    · exact Q3240930.fallback
    · exact Q3245970.fallback
    · exact Q3220140.fallback
    · exact Q3247860.fallback
    · exact Q3245970.fallback
    · exact Q3220140.fallback
    · exact Q3247860.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N449
namespace FM06.LowerSum6_450
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 450 = (12679755425176772781697714066187051929102307700988675329806856434793789041079745093582821813718460729908894818423365761252652436509996908281846485664659471385596037312929494280725823569884001400792523593/2795731231104668085988797494611924963150932204451122185289452290337036957479057120357523442531405881671854111253961818188036552456268704897704984801557563613329679882970114166744452961047040000000000000 : Rat) := by
  rw [ces_terms_cap 450 700 (by decide), primes_eq, entries_eq]
  exact s_0_451
end FM06.LowerSum6_450
namespace FM06.Lower.C6.N450
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 450 = base := by
  unfold coreData; simp only [show 450<NP by decide,ite_true,FM06.LowerSum6_450.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3270963≤q) (hi : q<3325684) :
    sumDiv q (wList anchor) 0 ≤ 1138994528177 ∨ Ankeny.Checker.checkGen q 450=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1138994528177) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3273270.fallback
    · exact Q3294060.fallback
    · exact Q3294060.fallback
    · exact Q3273270.fallback
    · exact Q3295110.fallback
    · exact Q3295110.fallback
    · exact Q3273270.fallback
    · exact Q3295110.fallback
    · exact Q3294060.fallback
    · exact Q3304290.fallback
    · exact Q3304290.fallback
    · exact Q3304290.fallback
    · exact Q3294060.fallback
    · exact Q3304290.fallback
    · exact Q3294060.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N450
namespace FM06.LowerSum6_451
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 451 = (792874138245234715734666167708441707958141139114511608318499721714856845404189252111758915082374530234574927635818675922271040848728682408332675789383111770971601299521020766450862003634168151450103153/174733201944041755374299843413245310196933262778195136580590768146064809842441070022345215158212867604490881953372613636752284528516794056106561550097347725833104992685632135421528310065440000000000000 : Rat) := by
  rw [ces_terms_cap 451 700 (by decide), primes_eq, entries_eq]
  exact s_0_452
end FM06.LowerSum6_451
namespace FM06.Lower.C6.N451
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 451 = base := by
  unfold coreData; simp only [show 451<NP by decide,ite_true,FM06.LowerSum6_451.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3325684≤q) (hi : q<3381320) :
    sumDiv q (wList anchor) 0 ≤ 1141134413240 ∨ Ankeny.Checker.checkGen q 451=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1141134413240) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3333330.fallback
    · exact Q3377220.fallback
    · exact Q3365670.fallback
    · exact Q3333330.fallback
    · exact Q3377220.fallback
    · exact Q3365670.fallback
    · exact Q3327870.fallback
    · exact Q3333330.fallback
    · exact Q3327870.fallback
    · exact Q3366510.fallback
    · exact Q3366510.fallback
    · exact Q3377220.fallback
    · exact Q3366510.fallback
    · exact Q3327870.fallback
    · exact Q3365670.fallback
    · exact Q3354780.fallback
    · exact Q3341910.fallback
    · exact Q3354780.fallback
    · exact Q3333330.fallback
    · exact Q3341910.fallback
    · exact Q3354780.fallback
    · exact Q3377220.fallback
    · exact Q3341910.fallback
    · exact Q3354780.fallback
    · exact Q3341910.fallback
    · exact Q3333330.fallback
    · exact Q3354780.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N451
namespace FM06.LowerSum6_452
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 452 = (25384378857635750733268720365416183013963957762193485101059745965184110284899884930816968346440362353479569413051418311267796748227228919425779904616284544049309438778181855199523096592922628899872801271/5591462462209336171977594989223849926301864408902244370578904580674073914958114240715046885062811763343708222507923636376073104912537409795409969603115127226659359765940228333488905922094080000000000000 : Rat) := by
  rw [ces_terms_cap 452 700 (by decide), primes_eq, entries_eq]
  exact s_0_453
end FM06.LowerSum6_452
namespace FM06.Lower.C6.N452
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 452 = base := by
  unfold coreData; simp only [show 452<NP by decide,ite_true,FM06.LowerSum6_452.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3381320≤q) (hi : q<3437887) :
    sumDiv q (wList anchor) 0 ≤ 1143180044156 ∨ Ankeny.Checker.checkGen q 452=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1143180044156) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3423420.fallback
    · exact Q3393390.fallback
    · exact Q3416490.fallback
    · exact Q3423420.fallback
    · exact Q3416490.fallback
    · exact Q3393390.fallback
    · exact Q3434340.fallback
    · exact Q3387930.fallback
    · exact Q3423420.fallback
    · exact Q3404310.fallback
    · exact Q3434340.fallback
    · exact Q3404310.fallback
    · exact Q3387930.fallback
    · exact Q3393390.fallback
    · exact Q3416490.fallback
    · exact Q3434340.fallback
    · exact Q3387930.fallback
    · exact Q3395490.fallback
    · exact Q3395490.fallback
    · exact Q3395490.fallback
    · exact Q3404310.fallback
    · exact Q3427710.fallback
    · exact Q3423420.fallback
    · exact Q3427710.fallback
    · exact Q3416490.fallback
    · exact Q3427710.fallback
    · exact Q3434340.fallback
    · exact Q3427710.fallback
    · exact Q3423420.fallback
    · exact Q3416490.fallback
    · exact Q3434340.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N452
namespace FM06.LowerSum6_453
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 453 = (3174591314610234891112643785311257923667639320453167494510326260689189212107129329741069183971649654304675881279897081257139238098389238036381858935083929012669310899776221136575617793475094305672495487/698932807776167021497199373652981240787733051112780546322363072584259239369764280089380860632851470417963527813490454547009138114067176224426246200389390903332419970742528541686113240261760000000000000 : Rat) := by
  rw [ces_terms_cap 453 700 (by decide), primes_eq, entries_eq]
  exact s_0_454
end FM06.LowerSum6_453
namespace FM06.Lower.C6.N453
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 453 = base := by
  unfold coreData; simp only [show 453<NP by decide,ite_true,FM06.LowerSum6_453.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3437887≤q) (hi : q<3498814) :
    sumDiv q (wList anchor) 0 ≤ 1145095876134 ∨ Ankeny.Checker.checkGen q 453=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1145095876134) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3453450.fallback
    · exact Q3483480.fallback
    · exact Q3495030.fallback
    · exact Q3467310.fallback
    · exact Q3453450.fallback
    · exact Q3483480.fallback
    · exact Q3467310.fallback
    · exact Q3495030.fallback
    · exact Q3475290.fallback
    · exact Q3453450.fallback
    · exact Q3483480.fallback
    · exact Q3469830.fallback
    · exact Q3469830.fallback
    · exact Q3475290.fallback
    · exact Q3495030.fallback
    · exact Q3475290.fallback
    · exact Q3467310.fallback
    · exact Q3469830.fallback
    · exact Q3453450.fallback
    · exact Q3483480.fallback
    · exact Q3453450.fallback
    · exact Q3483480.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N453
namespace FM06.LowerSum6_454
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 454 = (12704513881766104801042930121991060251576366614684033848603347534374477489623045587262114265237304967651459705746093577377424083192090006285510128496616413627245924090131995867528235800778034432567996823/2795731231104668085988797494611924963150932204451122185289452290337036957479057120357523442531405881671854111253961818188036552456268704897704984801557563613329679882970114166744452961047040000000000000 : Rat) := by
  rw [ces_terms_cap 454 700 (by decide), primes_eq, entries_eq]
  exact s_0_455
end FM06.LowerSum6_454
namespace FM06.Lower.C6.N454
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 454 = base := by
  unfold coreData; simp only [show 454<NP by decide,ite_true,FM06.LowerSum6_454.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3498814≤q) (hi : q<3553877) :
    sumDiv q (wList anchor) 0 ≤ 1147311972131 ∨ Ankeny.Checker.checkGen q 454=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1147311972131) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3543540.fallback
    · exact Q3550470.fallback
    · exact Q3504270.fallback
    · exact Q3504270.fallback
    · exact Q3550470.fallback
    · exact Q3543540.fallback
    · exact Q3527160.fallback
    · exact Q3527160.fallback
    · exact Q3543540.fallback
    · exact Q3527160.fallback
    · exact Q3530730.fallback
    · exact Q3530730.fallback
    · exact Q3530730.fallback
    · exact Q3550470.fallback
    · exact Q3504270.fallback
    · exact Q3504930.fallback
    · exact Q3504930.fallback
    · exact Q3543540.fallback
    · exact Q3504930.fallback
    · exact Q3527160.fallback
    · exact Q3504930.fallback
    · exact Q3527160.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N454
namespace FM06.LowerSum6_455
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 455 = (1588829434771944378200788464775792129325708361942847042439320982649234809955936002127247909746935092589959537345681169511199112116520996259703095682570226429280908715232236139626543589376259445849774531/349466403888083510748599686826490620393866525556390273161181536292129619684882140044690430316425735208981763906745227273504569057033588112213123100194695451666209985371264270843056620130880000000000000 : Rat) := by
  rw [ces_terms_cap 455 700 (by decide), primes_eq, entries_eq]
  exact s_0_456
end FM06.LowerSum6_455
namespace FM06.Lower.C6.N455
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 455 = base := by
  unfold coreData; simp only [show 455<NP by decide,ite_true,FM06.LowerSum6_455.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3553877≤q) (hi : q<3616859) :
    sumDiv q (wList anchor) 0 ≤ 1149253807041 ∨ Ankeny.Checker.checkGen q 455=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1149253807041) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3573570.fallback
    · exact Q3612840.fallback
    · exact Q3598980.fallback
    · exact Q3559710.fallback
    · exact Q3598980.fallback
    · exact Q3559710.fallback
    · exact Q3573570.fallback
    · exact Q3579030.fallback
    · exact Q3579030.fallback
    · exact Q3594990.fallback
    · exact Q3612840.fallback
    · exact Q3594990.fallback
    · exact Q3579030.fallback
    · exact Q3587010.fallback
    · exact Q3587010.fallback
    · exact Q3598980.fallback
    · exact Q3594990.fallback
    · exact Q3559710.fallback
    · exact Q3587010.fallback
    · exact Q3573570.fallback
    · exact Q3612840.fallback
    · exact Q3598980.fallback
    · exact Q3579030.fallback
    · exact Q3573570.fallback
    · exact Q3612840.fallback
    · exact Q3579030.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N455
namespace FM06.LowerSum6_456
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 456 = (50866920901911785031826752177051099537504266946292764049932780465617689791143433323415481636315359813518795837437126578177008793325122718570324019575854356301713736052375026075644019974613518714039368667/11182924924418672343955189978447699852603728817804488741157809161348147829916228481430093770125623526687416445015847272752146209825074819590819939206230254453318719531880456666977811844188160000000000000 : Rat) := by
  rw [ces_terms_cap 456 700 (by decide), primes_eq, entries_eq]
  exact s_0_457
end FM06.LowerSum6_456
namespace FM06.Lower.C6.N456
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 456 = base := by
  unfold coreData; simp only [show 456<NP by decide,ite_true,FM06.LowerSum6_456.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3616859≤q) (hi : q<3673780) :
    sumDiv q (wList anchor) 0 ≤ 1151461057246 ∨ Ankeny.Checker.checkGen q 456=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1151461057246) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3663660.fallback
    · exact Q3652110.fallback
    · exact Q3642870.fallback
    · exact Q3652110.fallback
    · exact Q3663660.fallback
    · exact Q3642870.fallback
    · exact Q3666390.fallback
    · exact Q3641820.fallback
    · exact Q3641820.fallback
    · exact Q3639090.fallback
    · exact Q3639090.fallback
    · exact Q3663660.fallback
    · exact Q3666390.fallback
    · exact Q3652110.fallback
    · exact Q3666390.fallback
    · exact Q3641820.fallback
    · exact Q3639090.fallback
    · exact Q3663660.fallback
    · exact Q3652110.fallback
    · exact Q3641820.fallback
    · exact Q3652110.fallback
    · exact Q3641820.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N456
namespace FM06.LowerSum6_457
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 457 = (1453579705766502362651407371145941835951348606570696742226386392329404641035273937498886855400264575113708183749346350700898309193497888362178652044684792258552056024124041599251554472220574470976949190809/319412293153708328824220113759412427039994004358540709669319924171006472391982276000847053309213121981009332210765137727983176118128699534562794513577951642822915926629335543550553750799624320000000000000 : Rat) := by
  rw [ces_terms_cap 457 700 (by decide), primes_eq, entries_eq]
  exact s_0_458
end FM06.LowerSum6_457
namespace FM06.Lower.C6.N457
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 457 = base := by
  unfold coreData; simp only [show 457<NP by decide,ite_true,FM06.LowerSum6_457.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3673780≤q) (hi : q<3735241) :
    sumDiv q (wList anchor) 0 ≤ 1153538412125 ∨ Ankeny.Checker.checkGen q 457=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1153538412125) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3723720.fallback
    · exact Q3693690.fallback
    · exact Q3730650.fallback
    · exact Q3691380.fallback
    · exact Q3723720.fallback
    · exact Q3675210.fallback
    · exact Q3693690.fallback
    · exact Q3675210.fallback
    · exact Q3691380.fallback
    · exact Q3682770.fallback
    · exact Q3704610.fallback
    · exact Q3720990.fallback
    · exact Q3723720.fallback
    · exact Q3693690.fallback
    · exact Q3720990.fallback
    · exact Q3704610.fallback
    · exact Q3682770.fallback
    · exact Q3730650.fallback
    · exact Q3691380.fallback
    · exact Q3682770.fallback
    · exact Q3704610.fallback
    · exact Q3720990.fallback
    · exact Q3675210.fallback
    · exact Q3723720.fallback
    · exact Q3693690.fallback
    · exact Q3730650.fallback
    · exact Q3691380.fallback
    · exact Q3723720.fallback
    · exact Q3693690.fallback
    · exact Q3730650.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N457
namespace FM06.LowerSum6_458
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 458 = (5817117209354729373591804586234246408386924635582622813803420907324413577753745925612079324299100921167177317467291970582523572709479927715844860880306592871726850548362552785393107597713205477251564208861/1277649172614833315296880455037649708159976017434162838677279696684025889567929104003388213236852487924037328843060550911932704472514798138251178054311806571291663706517342174202215003198497280000000000000 : Rat) := by
  rw [ces_terms_cap 458 700 (by decide), primes_eq, entries_eq]
  exact s_0_459
end FM06.LowerSum6_458
namespace FM06.Lower.C6.N458
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 458 = base := by
  unfold coreData; simp only [show 458<NP by decide,ite_true,FM06.LowerSum6_458.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3735241≤q) (hi : q<3797730) :
    sumDiv q (wList anchor) 0 ≤ 1155563641507 ∨ Ankeny.Checker.checkGen q 458=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1155563641507) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3774540.fallback
    · exact Q3772230.fallback
    · exact Q3795330.fallback
    · exact Q3774540.fallback
    · exact Q3795330.fallback
    · exact Q3772230.fallback
    · exact Q3786510.fallback
    · exact Q3786510.fallback
    · exact Q3762570.fallback
    · exact Q3762570.fallback
    · exact Q3774540.fallback
    · exact Q3786510.fallback
    · exact Q3762570.fallback
    · exact Q3795330.fallback
    · exact Q3749460.fallback
    · exact Q3749460.fallback
    · exact Q3749460.fallback
    · exact Q3774540.fallback
    · exact Q3749460.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N458
namespace FM06.LowerSum6_459
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 459 = (90935990659986580449459433773685594838077264208280530114859042277063288174358337081723157999261056661263475725293924154832158340011215749647716388503439502378425813255764920615068252460719161363581484699/19963268322106770551513757109963276689999625272408794354332495260687904524498892250052940831825820123813083263172821107998948507383043720910174657098621977676432245414333471471909609424976520000000000000 : Rat) := by
  rw [ces_terms_cap 459 700 (by decide), primes_eq, entries_eq]
  exact s_0_460
end FM06.LowerSum6_459
namespace FM06.Lower.C6.N459
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 459 = base := by
  unfold coreData; simp only [show 459<NP by decide,ite_true,FM06.LowerSum6_459.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3797730≤q) (hi : q<3861265) :
    sumDiv q (wList anchor) 0 ≤ 1157674572011 ∨ Ankeny.Checker.checkGen q 459=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1157674572011) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3813810.fallback
    · exact Q3809190.fallback
    · exact Q3818430.fallback
    · exact Q3818430.fallback
    · exact Q3809190.fallback
    · exact Q3805620.fallback
    · exact Q3852030.fallback
    · exact Q3838380.fallback
    · exact Q3830190.fallback
    · exact Q3838380.fallback
    · exact Q3805620.fallback
    · exact Q3830190.fallback
    · exact Q3852030.fallback
    · exact Q3859170.fallback
    · exact Q3805620.fallback
    · exact Q3859170.fallback
    · exact Q3818430.fallback
    · exact Q3838380.fallback
    · exact Q3859170.fallback
    · exact Q3830190.fallback
    · exact Q3818430.fallback
    · exact Q3805620.fallback
    · exact Q3838380.fallback
    · exact Q3818430.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N459
namespace FM06.LowerSum6_460
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 460 = (11645354962482893571572148489462135708197843233339375898201007288293221253081240809978550644537379908991237019184560475730013784745204960128024725974668078732549460127185441044636724733997930695008360788597/2555298345229666630593760910075299416319952034868325677354559393368051779135858208006776426473704975848074657686121101823865408945029596276502356108623613142583327413034684348404430006396994560000000000000 : Rat) := by
  rw [ces_terms_cap 460 700 (by decide), primes_eq, entries_eq]
  exact s_0_461
end FM06.LowerSum6_460
namespace FM06.Lower.C6.N460
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 460 = base := by
  unfold coreData; simp only [show 460<NP by decide,ite_true,FM06.LowerSum6_460.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3861265≤q) (hi : q<3925863) :
    sumDiv q (wList anchor) 0 ≤ 1159690750228 ∨ Ankeny.Checker.checkGen q 460=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1159690750228) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3873870.fallback
    · exact Q3906210.fallback
    · exact Q3878490.fallback
    · exact Q3873870.fallback
    · exact Q3878490.fallback
    · exact Q3906210.fallback
    · exact Q3892980.fallback
    · exact Q3892980.fallback
    · exact Q3873870.fallback
    · exact Q3892980.fallback
    · exact Q3873870.fallback
    · exact Q3892980.fallback
    · exact Q3879876.fallback
    · exact Q3879876.fallback
    · exact Q3879876.fallback
    · exact Q3879876.fallback
    · exact Q3879876.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N460
namespace FM06.LowerSum6_461
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 461 = (671381905278591313909966994654198597951912543488416015129591031670967655751855065619358451775225489413673291479665875715864214396656201949310014329917569348776028742075988143136162098338240508871819067059199/147249067143859539587965472443089128865437236009287267157556485042833983772703829236390491575547249233245302149162728492600244190457330485433448270759435707341364242176123685576805279118626811520000000000000 : Rat) := by
  rw [ces_terms_cap 461 700 (by decide), primes_eq, entries_eq]
  exact s_0_462
end FM06.LowerSum6_461
namespace FM06.Lower.C6.N461
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 461 = base := by
  unfold coreData; simp only [show 461<NP by decide,ite_true,FM06.LowerSum6_461.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3925863≤q) (hi : q<3991542) :
    sumDiv q (wList anchor) 0 ≤ 1161792782615 ∨ Ankeny.Checker.checkGen q 461=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1161792782615) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3933930.fallback
    · exact Q3966270.fallback
    · exact Q3931620.fallback
    · exact Q3952410.fallback
    · exact Q3931620.fallback
    · exact Q3952410.fallback
    · exact Q3966270.fallback
    · exact Q3991260.fallback
    · exact Q3977610.fallback
    · exact Q3991260.fallback
    · exact Q3977610.fallback
    · exact Q3934140.fallback
    · exact Q3934140.fallback
    · exact Q3991260.fallback
    · exact Q3934140.fallback
    · exact Q3931620.fallback
    · exact Q3977610.fallback
    · exact Q3931620.fallback
    · exact Q3991260.fallback
    · exact Q3934140.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N461
namespace FM06.LowerSum6_462
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 462 = (2686812371147652753370846000802511092885657836661729758599855944702120351207305616781758701330764195714052892722939229124882600927667636142898781636654782831839575848833307384875945831116901625657515538391171/588996268575438158351861889772356515461748944037149068630225940171335935090815316945561966302188996932981208596650913970400976761829321941733793083037742829365456968704494742307221116474507246080000000000000 : Rat) := by
  rw [ces_terms_cap 462 700 (by decide), primes_eq, entries_eq]
  exact s_0_463
end FM06.LowerSum6_462
namespace FM06.Lower.C6.N462
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 462 = base := by
  unfold coreData; simp only [show 462<NP by decide,ite_true,FM06.LowerSum6_462.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3991542≤q) (hi : q<4058319) :
    sumDiv q (wList anchor) 0 ≤ 1163771180590 ∨ Ankeny.Checker.checkGen q 462=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1163771180590) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3993990.fallback
    · exact Q4024020.fallback
    · exact Q4044810.fallback
    · exact Q4037880.fallback
    · exact Q4037880.fallback
    · exact Q4017090.fallback
    · exact Q4017090.fallback
    · exact Q4024020.fallback
    · exact Q4044810.fallback
    · exact Q4037670.fallback
    · exact Q4037670.fallback
    · exact Q4024020.fallback
    · exact Q4037670.fallback
    · exact Q4037880.fallback
    · exact Q4017090.fallback
    · exact Q3993990.fallback
    · exact Q4037880.fallback
    · exact Q4037670.fallback
    · exact Q3993990.fallback
    · exact Q4037880.fallback
    · exact Q4037670.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N462
namespace FM06.LowerSum6_463
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 463 = (155573299700838595158085320824897254400377638860349895630912628812936855913641206113031006869513789295121415423436496611417238988716357425188850975987627682184596385491731735960286379827037700468488749727034881/34088159043803483414614006870575133332348720136150002346974326287416067243380936468224398799739188197496287447531171646036956530090872007377843274680809366249525822063772633211030422115962106866880000000000000 : Rat) := by
  rw [ces_terms_cap 463 700 (by decide), primes_eq, entries_eq]
  exact s_0_464
end FM06.LowerSum6_463
namespace FM06.Lower.C6.N463
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 463 = base := by
  unfold coreData; simp only [show 463<NP by decide,ite_true,FM06.LowerSum6_463.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4058319≤q) (hi : q<4122188) :
    sumDiv q (wList anchor) 0 ≤ 1165961821813 ∨ Ankeny.Checker.checkGen q 463=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1165961821813) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4084080.fallback
    · exact Q4114110.fallback
    · exact Q4084080.fallback
    · exact Q4081770.fallback
    · exact Q4086390.fallback
    · exact Q4081770.fallback
    · exact Q4072530.fallback
    · exact Q4072530.fallback
    · exact Q4086390.fallback
    · exact Q4084080.fallback
    · exact Q4097730.fallback
    · exact Q4097730.fallback
    · exact Q4081770.fallback
    · exact Q4072530.fallback
    · exact Q4084080.fallback
    · exact Q4081770.fallback
    · exact Q4084080.fallback
    · exact Q4081770.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N463
namespace FM06.LowerSum6_464
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 464 = (4980735621257305540556854824899095195093033839596580874868713160070236888669017905750609588591934105691766639059887696162940455544202615058837354200636139622538577130093235994324831500661650957401962665832758817/1090821089401711469267648219858404266635159044356800075103178441197314151788189966983180761591654022319881198320997492673182608962907904236090984789785899719984826306040724262752973507710787419740160000000000000 : Rat) := by
  rw [ces_terms_cap 464 700 (by decide), primes_eq, entries_eq]
  exact s_0_465
end FM06.LowerSum6_464
namespace FM06.Lower.C6.N464
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 464 = base := by
  unfold coreData; simp only [show 464<NP by decide,ite_true,FM06.LowerSum6_464.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 4122188≤q) (hi : q<4194304) :
    sumDiv q (wList anchor) 0 ≤ 1167883225476 ∨ Ankeny.Checker.checkGen q 464=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1167883225476) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4144140.fallback
    · exact Q4174170.fallback
    · exact Q4162620.fallback
    · exact Q4125660.fallback
    · exact Q4144140.fallback
    · exact Q4153380.fallback
    · exact Q4153380.fallback
    · exact Q4125660.fallback
    · exact Q4162620.fallback
    · exact Q4130490.fallback
    · exact Q4144140.fallback
    · exact Q4130490.fallback
    · exact Q4162620.fallback
    · exact Q4125660.fallback
    · exact Q4153380.fallback
    · exact Q4157010.fallback
    · exact Q4157010.fallback
    · exact Q4144140.fallback
    · exact Q4157010.fallback
    · exact Q4153380.fallback
    · exact Q4157010.fallback
    · exact Q4144140.fallback
    · exact Q4157010.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C6.N464
namespace FM06.Lower.C6
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N447.blocks
theorem partOK0 : accepted 1024 part0 := N447.all_blocks
def part1 : BlockList := N448.blocks
theorem partOK1 : accepted 1024 part1 := N448.all_blocks
def part2 : BlockList := N449.blocks
theorem partOK2 : accepted 1024 part2 := N449.all_blocks
def part3 : BlockList := N450.blocks
theorem partOK3 : accepted 1024 part3 := N450.all_blocks
def part4 : BlockList := N451.blocks
theorem partOK4 : accepted 1024 part4 := N451.all_blocks
def part5 : BlockList := N452.blocks
theorem partOK5 : accepted 1024 part5 := N452.all_blocks
def part6 : BlockList := N453.blocks
theorem partOK6 : accepted 1024 part6 := N453.all_blocks
def part7 : BlockList := N454.blocks
theorem partOK7 : accepted 1024 part7 := N454.all_blocks
def part8 : BlockList := N455.blocks
theorem partOK8 : accepted 1024 part8 := N455.all_blocks
def part9 : BlockList := N456.blocks
theorem partOK9 : accepted 1024 part9 := N456.all_blocks
def part10 : BlockList := N457.blocks
theorem partOK10 : accepted 1024 part10 := N457.all_blocks
def part11 : BlockList := N458.blocks
theorem partOK11 : accepted 1024 part11 := N458.all_blocks
def part12 : BlockList := N459.blocks
theorem partOK12 : accepted 1024 part12 := N459.all_blocks
def part13 : BlockList := N460.blocks
theorem partOK13 : accepted 1024 part13 := N460.all_blocks
def part14 : BlockList := N461.blocks
theorem partOK14 : accepted 1024 part14 := N461.all_blocks
def part15 : BlockList := N462.blocks
theorem partOK15 : accepted 1024 part15 := N462.all_blocks
def part16 : BlockList := N463.blocks
theorem partOK16 : accepted 1024 part16 := N463.all_blocks
def part17 : BlockList := N464.blocks
theorem partOK17 : accepted 1024 part17 := N464.all_blocks
def schedule : BlockList := ((((part0 ++ part1) ++ (part2 ++ part3)) ++ ((part4 ++ part5) ++ (part6 ++ (part7 ++ part8)))) ++ (((part9 ++ part10) ++ (part11 ++ part12)) ++ ((part13 ++ part14) ++ (part15 ++ (part16 ++ part17)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join partOK0 partOK1) (join partOK2 partOK3)) (join (join partOK4 partOK5) (join partOK6 (join partOK7 partOK8)))) (join (join (join partOK9 partOK10) (join partOK11 partOK12)) (join (join partOK13 partOK14) (join partOK15 (join partOK16 partOK17)))))
theorem row_count : schedule.length = 295 := by decide +kernel
theorem closed : checkChunk 1024 10 3145728 4194304 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 3145728 ≤ q → q < 4194304 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C6
namespace FM06.Lower.C5
open FM06.Search Ankeny.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q2102100
abbrev gs := gensFor 2102100 423 2102100
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2102100 gs 1 := initial_cover _ _
theorem level4 : Covers 2102100 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2102100 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level300 : Covers 2102100 gs 300 :=
  enlarge_seeds (n:=25) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level14700 : Covers 2102100 gs 14700 :=
  enlarge_seeds (n:=49) (ws:=words300) level300 ok (by decide) (by decide) (by decide) step300
theorem level161700 : Covers 2102100 gs 161700 :=
  enlarge_seeds (n:=11) (ws:=words14700) level14700 ok (by decide) (by decide) (by decide) step14700
theorem level2102100 : Covers 2102100 gs 2102100 :=
  enlarge_seeds (n:=13) (ws:=words161700) level161700 ok (by decide) (by decide) (by decide) step161700
theorem fallback : checkGen 2102100 423 = true := check_of_cover (by decide) level2102100
#print axioms fallback
end Q2102100
namespace Q2106720
abbrev gs := gensFor 2106720 423 2106720
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2106720 gs 1 := initial_cover _ _
theorem level32 : Covers 2106720 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level288 : Covers 2106720 gs 288 :=
  enlarge_seeds (n:=9) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level1440 : Covers 2106720 gs 1440 :=
  enlarge_seeds (n:=5) (ws:=words288) level288 ok (by decide) (by decide) (by decide) step288
theorem level10080 : Covers 2106720 gs 10080 :=
  enlarge_seeds (n:=7) (ws:=words1440) level1440 ok (by decide) (by decide) (by decide) step1440
theorem level110880 : Covers 2106720 gs 110880 :=
  enlarge_seeds (n:=11) (ws:=words10080) level10080 ok (by decide) (by decide) (by decide) step10080
theorem level2106720 : Covers 2106720 gs 2106720 :=
  enlarge_seeds (n:=19) (ws:=words110880) level110880 ok (by decide) (by decide) (by decide) step110880
theorem fallback : checkGen 2106720 423 = true := check_of_cover (by decide) level2106720
#print axioms fallback
end Q2106720
namespace Q2102730
abbrev gs := gensFor 2102730 423 2102730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2102730 gs 1 := initial_cover _ _
theorem level2 : Covers 2102730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2102730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2102730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2102730 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 2102730 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level67830 : Covers 2102730 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level2102730 : Covers 2102730 gs 2102730 :=
  enlarge_seeds (n:=31) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) step67830
theorem fallback : checkGen 2102730 423 = true := check_of_cover (by decide) level2102730
#print axioms fallback
end Q2102730
namespace Q2132130
abbrev gs := gensFor 2132130 424 2132130
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2132130 gs 1 := initial_cover _ _
theorem level2 : Covers 2132130 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2132130 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2132130 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2132130 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2132130 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 2132130 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2132130 : Covers 2132130 gs 2132130 :=
  enlarge_seeds (n:=71) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 2132130 424 = true := check_of_cover (by decide) level2132130
#print axioms fallback
end Q2132130
namespace Q2120580
abbrev gs := gensFor 2120580 424 2120580
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2120580 gs 1 := initial_cover _ _
theorem level4 : Covers 2120580 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level324 : Covers 2120580 gs 324 :=
  enlarge_seeds (n:=81) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level1620 : Covers 2120580 gs 1620 :=
  enlarge_seeds (n:=5) (ws:=words324) level324 ok (by decide) (by decide) (by decide) step324
theorem level11340 : Covers 2120580 gs 11340 :=
  enlarge_seeds (n:=7) (ws:=words1620) level1620 ok (by decide) (by decide) (by decide) step1620
theorem level124740 : Covers 2120580 gs 124740 :=
  enlarge_seeds (n:=11) (ws:=words11340) level11340 ok (by decide) (by decide) (by decide) step11340
theorem level2120580 : Covers 2120580 gs 2120580 :=
  enlarge_seeds (n:=17) (ws:=words124740) level124740 ok (by decide) (by decide) (by decide) step124740
theorem fallback : checkGen 2120580 424 = true := check_of_cover (by decide) level2120580
#print axioms fallback
end Q2120580
namespace Q2125200
abbrev gs := gensFor 2125200 424 2125200
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2125200 gs 1 := initial_cover _ _
theorem level16 : Covers 2125200 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 2125200 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level1200 : Covers 2125200 gs 1200 :=
  enlarge_seeds (n:=25) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level8400 : Covers 2125200 gs 8400 :=
  enlarge_seeds (n:=7) (ws:=words1200) level1200 ok (by decide) (by decide) (by decide) step1200
theorem level92400 : Covers 2125200 gs 92400 :=
  enlarge_seeds (n:=11) (ws:=words8400) level8400 ok (by decide) (by decide) (by decide) step8400
theorem level2125200 : Covers 2125200 gs 2125200 :=
  enlarge_seeds (n:=23) (ws:=words92400) level92400 ok (by decide) (by decide) (by decide) step92400
theorem fallback : checkGen 2125200 424 = true := check_of_cover (by decide) level2125200
#print axioms fallback
end Q2125200
namespace Q2134860
abbrev gs := gensFor 2134860 424 2134860
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2134860 gs 1 := initial_cover _ _
theorem level4 : Covers 2134860 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2134860 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2134860 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2134860 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 2134860 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level92820 : Covers 2134860 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level2134860 : Covers 2134860 gs 2134860 :=
  enlarge_seeds (n:=23) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) step92820
theorem fallback : checkGen 2134860 424 = true := check_of_cover (by decide) level2134860
#print axioms fallback
end Q2134860
namespace Q2126670
abbrev gs := gensFor 2126670 424 2126670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2126670 gs 1 := initial_cover _ _
theorem level2 : Covers 2126670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2126670 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2126670 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2126670 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2126670 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 2126670 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2126670 : Covers 2126670 gs 2126670 :=
  enlarge_seeds (n:=41) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 2126670 424 = true := check_of_cover (by decide) level2126670
#print axioms fallback
end Q2126670
namespace Q2114970
abbrev gs := gensFor 2114970 424 2114970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2114970 gs 1 := initial_cover _ _
theorem level2 : Covers 2114970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2114970 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2114970 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 2114970 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 2114970 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level72930 : Covers 2114970 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level2114970 : Covers 2114970 gs 2114970 :=
  enlarge_seeds (n:=29) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) step72930
theorem fallback : checkGen 2114970 424 = true := check_of_cover (by decide) level2114970
#print axioms fallback
end Q2114970
namespace Q2162160
abbrev gs := gensFor 2162160 425 2162160
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2162160 gs 1 := initial_cover _ _
theorem level16 : Covers 2162160 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level432 : Covers 2162160 gs 432 :=
  enlarge_seeds (n:=27) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level2160 : Covers 2162160 gs 2160 :=
  enlarge_seeds (n:=5) (ws:=words432) level432 ok (by decide) (by decide) (by decide) step432
theorem level15120 : Covers 2162160 gs 15120 :=
  enlarge_seeds (n:=7) (ws:=words2160) level2160 ok (by decide) (by decide) (by decide) step2160
theorem level166320 : Covers 2162160 gs 166320 :=
  enlarge_seeds (n:=11) (ws:=words15120) level15120 ok (by decide) (by decide) (by decide) step15120
theorem level2162160 : Covers 2162160 gs 2162160 :=
  enlarge_seeds (n:=13) (ws:=words166320) level166320 ok (by decide) (by decide) (by decide) step166320
theorem fallback : checkGen 2162160 425 = true := check_of_cover (by decide) level2162160
#print axioms fallback
end Q2162160
namespace Q2159850
abbrev gs := gensFor 2159850 425 2159850
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2159850 gs 1 := initial_cover _ _
theorem level2 : Covers 2159850 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2159850 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 2159850 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 2159850 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level127050 : Covers 2159850 gs 127050 :=
  enlarge_seeds (n:=121) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level2159850 : Covers 2159850 gs 2159850 :=
  enlarge_seeds (n:=17) (ws:=words127050) level127050 ok (by decide) (by decide) (by decide) step127050
theorem fallback : checkGen 2159850 425 = true := check_of_cover (by decide) level2159850
#print axioms fallback
end Q2159850
namespace Q2150610
abbrev gs := gensFor 2150610 425 2150610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2150610 gs 1 := initial_cover _ _
theorem level2 : Covers 2150610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2150610 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2150610 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level10290 : Covers 2150610 gs 10290 :=
  enlarge_seeds (n:=343) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level113190 : Covers 2150610 gs 113190 :=
  enlarge_seeds (n:=11) (ws:=words10290) level10290 ok (by decide) (by decide) (by decide) step10290
theorem level2150610 : Covers 2150610 gs 2150610 :=
  enlarge_seeds (n:=19) (ws:=words113190) level113190 ok (by decide) (by decide) (by decide) step113190
theorem fallback : checkGen 2150610 425 = true := check_of_cover (by decide) level2150610
#print axioms fallback
end Q2150610
namespace Q2178330
abbrev gs := gensFor 2178330 425 2178330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2178330 gs 1 := initial_cover _ _
theorem level2 : Covers 2178330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2178330 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2178330 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2178330 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2178330 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 2178330 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2178330 : Covers 2178330 gs 2178330 :=
  enlarge_seeds (n:=41) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 2178330 425 = true := check_of_cover (by decide) level2178330
#print axioms fallback
end Q2178330
namespace Q2192190
abbrev gs := gensFor 2192190 426 2192190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2192190 gs 1 := initial_cover _ _
theorem level2 : Covers 2192190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2192190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2192190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2192190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2192190 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 2192190 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2192190 : Covers 2192190 gs 2192190 :=
  enlarge_seeds (n:=73) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 2192190 426 = true := check_of_cover (by decide) level2192190
#print axioms fallback
end Q2192190
namespace Q2199120
abbrev gs := gensFor 2199120 426 2199120
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2199120 gs 1 := initial_cover _ _
theorem level16 : Covers 2199120 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 2199120 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 2199120 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level11760 : Covers 2199120 gs 11760 :=
  enlarge_seeds (n:=49) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level129360 : Covers 2199120 gs 129360 :=
  enlarge_seeds (n:=11) (ws:=words11760) level11760 ok (by decide) (by decide) (by decide) step11760
theorem level2199120 : Covers 2199120 gs 2199120 :=
  enlarge_seeds (n:=17) (ws:=words129360) level129360 ok (by decide) (by decide) (by decide) step129360
theorem fallback : checkGen 2199120 426 = true := check_of_cover (by decide) level2199120
#print axioms fallback
end Q2199120
namespace Q2194500
abbrev gs := gensFor 2194500 426 2194500
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2194500 gs 1 := initial_cover _ _
theorem level4 : Covers 2194500 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2194500 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level1500 : Covers 2194500 gs 1500 :=
  enlarge_seeds (n:=125) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level10500 : Covers 2194500 gs 10500 :=
  enlarge_seeds (n:=7) (ws:=words1500) level1500 ok (by decide) (by decide) (by decide) step1500
theorem level115500 : Covers 2194500 gs 115500 :=
  enlarge_seeds (n:=11) (ws:=words10500) level10500 ok (by decide) (by decide) (by decide) step10500
theorem level2194500 : Covers 2194500 gs 2194500 :=
  enlarge_seeds (n:=19) (ws:=words115500) level115500 ok (by decide) (by decide) (by decide) step115500
theorem fallback : checkGen 2194500 426 = true := check_of_cover (by decide) level2194500
#print axioms fallback
end Q2194500
namespace Q2181270
abbrev gs := gensFor 2181270 426 2181270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2181270 gs 1 := initial_cover _ _
theorem level2 : Covers 2181270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2181270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2181270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2181270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2181270 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 2181270 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2181270 : Covers 2181270 gs 2181270 :=
  enlarge_seeds (n:=47) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 2181270 426 = true := check_of_cover (by decide) level2181270
#print axioms fallback
end Q2181270
namespace Q2222220
abbrev gs := gensFor 2222220 427 2222220
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2222220 gs 1 := initial_cover _ _
theorem level4 : Covers 2222220 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2222220 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2222220 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2222220 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 2222220 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 2222220 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level2222220 : Covers 2222220 gs 2222220 :=
  enlarge_seeds (n:=37) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 2222220 427 = true := check_of_cover (by decide) level2222220
#print axioms fallback
end Q2222220
namespace Q2252250
abbrev gs := gensFor 2252250 427 2252250
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2252250 gs 1 := initial_cover _ _
theorem level2 : Covers 2252250 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 2252250 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level2250 : Covers 2252250 gs 2250 :=
  enlarge_seeds (n:=125) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level15750 : Covers 2252250 gs 15750 :=
  enlarge_seeds (n:=7) (ws:=words2250) level2250 ok (by decide) (by decide) (by decide) step2250
theorem level173250 : Covers 2252250 gs 173250 :=
  enlarge_seeds (n:=11) (ws:=words15750) level15750 ok (by decide) (by decide) (by decide) step15750
theorem level2252250 : Covers 2252250 gs 2252250 :=
  enlarge_seeds (n:=13) (ws:=words173250) level173250 ok (by decide) (by decide) (by decide) step173250
theorem fallback : checkGen 2252250 427 = true := check_of_cover (by decide) level2252250
#print axioms fallback
end Q2252250
namespace Q2238390
abbrev gs := gensFor 2238390 427 2238390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2238390 gs 1 := initial_cover _ _
theorem level2 : Covers 2238390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 2238390 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 2238390 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 2238390 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 2238390 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level117810 : Covers 2238390 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level2238390 : Covers 2238390 gs 2238390 :=
  enlarge_seeds (n:=19) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) step117810
theorem fallback : checkGen 2238390 427 = true := check_of_cover (by decide) level2238390
#print axioms fallback
end Q2238390
namespace Q2227680
abbrev gs := gensFor 2227680 427 2227680
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2227680 gs 1 := initial_cover _ _
theorem level32 : Covers 2227680 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level288 : Covers 2227680 gs 288 :=
  enlarge_seeds (n:=9) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level1440 : Covers 2227680 gs 1440 :=
  enlarge_seeds (n:=5) (ws:=words288) level288 ok (by decide) (by decide) (by decide) step288
theorem level10080 : Covers 2227680 gs 10080 :=
  enlarge_seeds (n:=7) (ws:=words1440) level1440 ok (by decide) (by decide) (by decide) step1440
theorem level131040 : Covers 2227680 gs 131040 :=
  enlarge_seeds (n:=13) (ws:=words10080) level10080 ok (by decide) (by decide) (by decide) step10080
theorem level2227680 : Covers 2227680 gs 2227680 :=
  enlarge_seeds (n:=17) (ws:=words131040) level131040 ok (by decide) (by decide) (by decide) step131040
theorem fallback : checkGen 2227680 427 = true := check_of_cover (by decide) level2227680
#print axioms fallback
end Q2227680
namespace Q2230410
abbrev gs := gensFor 2230410 427 2230410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2230410 gs 1 := initial_cover _ _
theorem level2 : Covers 2230410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2230410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2230410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2230410 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2230410 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 2230410 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2230410 : Covers 2230410 gs 2230410 :=
  enlarge_seeds (n:=43) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 2230410 427 = true := check_of_cover (by decide) level2230410
#print axioms fallback
end Q2230410
namespace Q2282280
abbrev gs := gensFor 2282280 428 2282280
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2282280 gs 1 := initial_cover _ _
theorem level8 : Covers 2282280 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 2282280 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 2282280 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 2282280 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 2282280 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level120120 : Covers 2282280 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level2282280 : Covers 2282280 gs 2282280 :=
  enlarge_seeds (n:=19) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) step120120
theorem fallback : checkGen 2282280 428 = true := check_of_cover (by decide) level2282280
#print axioms fallback
end Q2282280
namespace Q2277660
abbrev gs := gensFor 2277660 428 2277660
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2277660 gs 1 := initial_cover _ _
theorem level4 : Covers 2277660 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2277660 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2277660 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2277660 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 2277660 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level78540 : Covers 2277660 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level2277660 : Covers 2277660 gs 2277660 :=
  enlarge_seeds (n:=29) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) step78540
theorem fallback : checkGen 2277660 428 = true := check_of_cover (by decide) level2277660
#print axioms fallback
end Q2277660
namespace Q2284590
abbrev gs := gensFor 2284590 428 2284590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2284590 gs 1 := initial_cover _ _
theorem level2 : Covers 2284590 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2284590 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2284590 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2284590 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2284590 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 2284590 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2284590 : Covers 2284590 gs 2284590 :=
  enlarge_seeds (n:=43) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 2284590 428 = true := check_of_cover (by decide) level2284590
#print axioms fallback
end Q2284590
namespace Q2260830
abbrev gs := gensFor 2260830 428 2260830
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2260830 gs 1 := initial_cover _ _
theorem level2 : Covers 2260830 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2260830 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2260830 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 2260830 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 2260830 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level72930 : Covers 2260830 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level2260830 : Covers 2260830 gs 2260830 :=
  enlarge_seeds (n:=31) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) step72930
theorem fallback : checkGen 2260830 428 = true := check_of_cover (by decide) level2260830
#print axioms fallback
end Q2260830
namespace Q2312310
abbrev gs := gensFor 2312310 429 2312310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2312310 gs 1 := initial_cover _ _
theorem level2 : Covers 2312310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2312310 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2312310 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 2312310 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level177870 : Covers 2312310 gs 177870 :=
  enlarge_seeds (n:=121) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level2312310 : Covers 2312310 gs 2312310 :=
  enlarge_seeds (n:=13) (ws:=words177870) level177870 ok (by decide) (by decide) (by decide) step177870
theorem fallback : checkGen 2312310 429 = true := check_of_cover (by decide) level2312310
#print axioms fallback
end Q2312310
namespace Q2316930
abbrev gs := gensFor 2316930 429 2316930
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2316930 gs 1 := initial_cover _ _
theorem level2 : Covers 2316930 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2316930 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2316930 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2316930 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2316930 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 2316930 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2316930 : Covers 2316930 gs 2316930 :=
  enlarge_seeds (n:=59) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 2316930 429 = true := check_of_cover (by decide) level2316930
#print axioms fallback
end Q2316930
namespace Q2326170
abbrev gs := gensFor 2326170 429 2326170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2326170 gs 1 := initial_cover _ _
theorem level2 : Covers 2326170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2326170 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2326170 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2326170 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2326170 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 2326170 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2326170 : Covers 2326170 gs 2326170 :=
  enlarge_seeds (n:=53) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 2326170 429 = true := check_of_cover (by decide) level2326170
#print axioms fallback
end Q2326170
namespace Q2323230
abbrev gs := gensFor 2323230 429 2323230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2323230 gs 1 := initial_cover _ _
theorem level2 : Covers 2323230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2323230 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2323230 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2323230 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2323230 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level62790 : Covers 2323230 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2323230 : Covers 2323230 gs 2323230 :=
  enlarge_seeds (n:=37) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) step62790
theorem fallback : checkGen 2323230 429 = true := check_of_cover (by decide) level2323230
#print axioms fallback
end Q2323230
namespace Q2372370
abbrev gs := gensFor 2372370 430 2372370
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2372370 gs 1 := initial_cover _ _
theorem level2 : Covers 2372370 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2372370 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2372370 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2372370 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2372370 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 2372370 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2372370 : Covers 2372370 gs 2372370 :=
  enlarge_seeds (n:=79) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 2372370 430 = true := check_of_cover (by decide) level2372370
#print axioms fallback
end Q2372370
namespace Q2342340
abbrev gs := gensFor 2342340 430 2342340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2342340 gs 1 := initial_cover _ _
theorem level4 : Covers 2342340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 2342340 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 2342340 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 2342340 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level13860 : Covers 2342340 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level2342340 : Covers 2342340 gs 2342340 :=
  enlarge_seeds (n:=169) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) step13860
theorem fallback : checkGen 2342340 430 = true := check_of_cover (by decide) level2342340
#print axioms fallback
end Q2342340
namespace Q2356200
abbrev gs := gensFor 2356200 430 2356200
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2356200 gs 1 := initial_cover _ _
theorem level8 : Covers 2356200 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 2356200 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level1800 : Covers 2356200 gs 1800 :=
  enlarge_seeds (n:=25) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level12600 : Covers 2356200 gs 12600 :=
  enlarge_seeds (n:=7) (ws:=words1800) level1800 ok (by decide) (by decide) (by decide) step1800
theorem level138600 : Covers 2356200 gs 138600 :=
  enlarge_seeds (n:=11) (ws:=words12600) level12600 ok (by decide) (by decide) (by decide) step12600
theorem level2356200 : Covers 2356200 gs 2356200 :=
  enlarge_seeds (n:=17) (ws:=words138600) level138600 ok (by decide) (by decide) (by decide) step138600
theorem fallback : checkGen 2356200 430 = true := check_of_cover (by decide) level2356200
#print axioms fallback
end Q2356200
namespace Q2370060
abbrev gs := gensFor 2370060 430 2370060
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2370060 gs 1 := initial_cover _ _
theorem level4 : Covers 2370060 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level324 : Covers 2370060 gs 324 :=
  enlarge_seeds (n:=81) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level1620 : Covers 2370060 gs 1620 :=
  enlarge_seeds (n:=5) (ws:=words324) level324 ok (by decide) (by decide) (by decide) step324
theorem level11340 : Covers 2370060 gs 11340 :=
  enlarge_seeds (n:=7) (ws:=words1620) level1620 ok (by decide) (by decide) (by decide) step1620
theorem level124740 : Covers 2370060 gs 124740 :=
  enlarge_seeds (n:=11) (ws:=words11340) level11340 ok (by decide) (by decide) (by decide) step11340
theorem level2370060 : Covers 2370060 gs 2370060 :=
  enlarge_seeds (n:=19) (ws:=words124740) level124740 ok (by decide) (by decide) (by decide) step124740
theorem fallback : checkGen 2370060 430 = true := check_of_cover (by decide) level2370060
#print axioms fallback
end Q2370060
namespace Q2363790
abbrev gs := gensFor 2363790 430 2363790
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2363790 gs 1 := initial_cover _ _
theorem level2 : Covers 2363790 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2363790 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2363790 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 2363790 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 2363790 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level81510 : Covers 2363790 gs 81510 :=
  enlarge_seeds (n:=19) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level2363790 : Covers 2363790 gs 2363790 :=
  enlarge_seeds (n:=29) (ws:=words81510) level81510 ok (by decide) (by decide) (by decide) step81510
theorem fallback : checkGen 2363790 430 = true := check_of_cover (by decide) level2363790
#print axioms fallback
end Q2363790
namespace Q2348346
abbrev gs := gensFor 2348346 430 2348346
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2348346 gs 1 := initial_cover _ _
theorem level2 : Covers 2348346 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2348346 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level42 : Covers 2348346 gs 42 :=
  enlarge_seeds (n:=7) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level462 : Covers 2348346 gs 462 :=
  enlarge_seeds (n:=11) (ws:=words42) level42 ok (by decide) (by decide) (by decide) step42
theorem level6006 : Covers 2348346 gs 6006 :=
  enlarge_seeds (n:=13) (ws:=words462) level462 ok (by decide) (by decide) (by decide) step462
theorem level102102 : Covers 2348346 gs 102102 :=
  enlarge_seeds (n:=17) (ws:=words6006) level6006 ok (by decide) (by decide) (by decide) step6006
theorem level2348346 : Covers 2348346 gs 2348346 :=
  enlarge_seeds (n:=23) (ws:=words102102) level102102 ok (by decide) (by decide) (by decide) step102102
theorem fallback : checkGen 2348346 430 = true := check_of_cover (by decide) level2348346
#print axioms fallback
end Q2348346
namespace Q2402400
abbrev gs := gensFor 2402400 431 2402400
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2402400 gs 1 := initial_cover _ _
theorem level32 : Covers 2402400 gs 32 :=
  enlarge_seeds (n:=32) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level96 : Covers 2402400 gs 96 :=
  enlarge_seeds (n:=3) (ws:=words32) level32 ok (by decide) (by decide) (by decide) step32
theorem level2400 : Covers 2402400 gs 2400 :=
  enlarge_seeds (n:=25) (ws:=words96) level96 ok (by decide) (by decide) (by decide) step96
theorem level16800 : Covers 2402400 gs 16800 :=
  enlarge_seeds (n:=7) (ws:=words2400) level2400 ok (by decide) (by decide) (by decide) step2400
theorem level184800 : Covers 2402400 gs 184800 :=
  enlarge_seeds (n:=11) (ws:=words16800) level16800 ok (by decide) (by decide) (by decide) step16800
theorem level2402400 : Covers 2402400 gs 2402400 :=
  enlarge_seeds (n:=13) (ws:=words184800) level184800 ok (by decide) (by decide) (by decide) step184800
theorem fallback : checkGen 2402400 431 = true := check_of_cover (by decide) level2402400
#print axioms fallback
end Q2402400
namespace Q2395470
abbrev gs := gensFor 2395470 431 2395470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2395470 gs 1 := initial_cover _ _
theorem level2 : Covers 2395470 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2395470 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2395470 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2395470 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2395470 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 2395470 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2395470 : Covers 2395470 gs 2395470 :=
  enlarge_seeds (n:=61) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 2395470 431 = true := check_of_cover (by decide) level2395470
#print axioms fallback
end Q2395470
namespace Q2413950
abbrev gs := gensFor 2413950 431 2413950
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2413950 gs 1 := initial_cover _ _
theorem level2 : Covers 2413950 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2413950 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 2413950 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 2413950 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level127050 : Covers 2413950 gs 127050 :=
  enlarge_seeds (n:=121) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level2413950 : Covers 2413950 gs 2413950 :=
  enlarge_seeds (n:=19) (ws:=words127050) level127050 ok (by decide) (by decide) (by decide) step127050
theorem fallback : checkGen 2413950 431 = true := check_of_cover (by decide) level2413950
#print axioms fallback
end Q2413950
namespace Q2386020
abbrev gs := gensFor 2386020 431 2386020
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2386020 gs 1 := initial_cover _ _
theorem level4 : Covers 2386020 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2386020 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2386020 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2386020 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 2386020 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level103740 : Covers 2386020 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level2386020 : Covers 2386020 gs 2386020 :=
  enlarge_seeds (n:=23) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) step103740
theorem fallback : checkGen 2386020 431 = true := check_of_cover (by decide) level2386020
#print axioms fallback
end Q2386020
namespace Q2381190
abbrev gs := gensFor 2381190 431 2381190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2381190 gs 1 := initial_cover _ _
theorem level2 : Covers 2381190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2381190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2381190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2381190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 2381190 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level82110 : Covers 2381190 gs 82110 :=
  enlarge_seeds (n:=23) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level2381190 : Covers 2381190 gs 2381190 :=
  enlarge_seeds (n:=29) (ws:=words82110) level82110 ok (by decide) (by decide) (by decide) step82110
theorem fallback : checkGen 2381190 431 = true := check_of_cover (by decide) level2381190
#print axioms fallback
end Q2381190
namespace Q2432430
abbrev gs := gensFor 2432430 432 2432430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2432430 gs 1 := initial_cover _ _
theorem level2 : Covers 2432430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level486 : Covers 2432430 gs 486 :=
  enlarge_seeds (n:=243) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level2430 : Covers 2432430 gs 2430 :=
  enlarge_seeds (n:=5) (ws:=words486) level486 ok (by decide) (by decide) (by decide) step486
theorem level17010 : Covers 2432430 gs 17010 :=
  enlarge_seeds (n:=7) (ws:=words2430) level2430 ok (by decide) (by decide) (by decide) step2430
theorem level187110 : Covers 2432430 gs 187110 :=
  enlarge_seeds (n:=11) (ws:=words17010) level17010 ok (by decide) (by decide) (by decide) step17010
theorem level2432430 : Covers 2432430 gs 2432430 :=
  enlarge_seeds (n:=13) (ws:=words187110) level187110 ok (by decide) (by decide) (by decide) step187110
theorem fallback : checkGen 2432430 432 = true := check_of_cover (by decide) level2432430
#print axioms fallback
end Q2432430
namespace Q2434740
abbrev gs := gensFor 2434740 432 2434740
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2434740 gs 1 := initial_cover _ _
theorem level4 : Covers 2434740 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2434740 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2434740 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2434740 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 2434740 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level78540 : Covers 2434740 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level2434740 : Covers 2434740 gs 2434740 :=
  enlarge_seeds (n:=31) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) step78540
theorem fallback : checkGen 2434740 432 = true := check_of_cover (by decide) level2434740
#print axioms fallback
end Q2434740
namespace Q2437890
abbrev gs := gensFor 2437890 432 2437890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2437890 gs 1 := initial_cover _ _
theorem level2 : Covers 2437890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2437890 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2437890 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2437890 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2437890 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 2437890 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2437890 : Covers 2437890 gs 2437890 :=
  enlarge_seeds (n:=47) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 2437890 432 = true := check_of_cover (by decide) level2437890
#print axioms fallback
end Q2437890
namespace Q2454270
abbrev gs := gensFor 2454270 432 2454270
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2454270 gs 1 := initial_cover _ _
theorem level2 : Covers 2454270 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2454270 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2454270 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2454270 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2454270 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level79170 : Covers 2454270 gs 79170 :=
  enlarge_seeds (n:=29) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2454270 : Covers 2454270 gs 2454270 :=
  enlarge_seeds (n:=31) (ws:=words79170) level79170 ok (by decide) (by decide) (by decide) step79170
theorem fallback : checkGen 2454270 432 = true := check_of_cover (by decide) level2454270
#print axioms fallback
end Q2454270
namespace Q2451570
abbrev gs := gensFor 2451570 432 2451570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2451570 gs 1 := initial_cover _ _
theorem level2 : Covers 2451570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2451570 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2451570 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 2451570 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level5610 : Covers 2451570 gs 5610 :=
  enlarge_seeds (n:=17) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level106590 : Covers 2451570 gs 106590 :=
  enlarge_seeds (n:=19) (ws:=words5610) level5610 ok (by decide) (by decide) (by decide) step5610
theorem level2451570 : Covers 2451570 gs 2451570 :=
  enlarge_seeds (n:=23) (ws:=words106590) level106590 ok (by decide) (by decide) (by decide) step106590
theorem fallback : checkGen 2451570 432 = true := check_of_cover (by decide) level2451570
#print axioms fallback
end Q2451570
namespace Q2462460
abbrev gs := gensFor 2462460 433 2462460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2462460 gs 1 := initial_cover _ _
theorem level4 : Covers 2462460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2462460 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2462460 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2462460 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 2462460 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 2462460 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level2462460 : Covers 2462460 gs 2462460 :=
  enlarge_seeds (n:=41) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 2462460 433 = true := check_of_cover (by decide) level2462460
#print axioms fallback
end Q2462460
namespace Q2492490
abbrev gs := gensFor 2492490 433 2492490
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2492490 gs 1 := initial_cover _ _
theorem level2 : Covers 2492490 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2492490 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2492490 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2492490 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2492490 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 2492490 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2492490 : Covers 2492490 gs 2492490 :=
  enlarge_seeds (n:=83) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 2492490 433 = true := check_of_cover (by decide) level2492490
#print axioms fallback
end Q2492490
namespace Q2474010
abbrev gs := gensFor 2474010 433 2474010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2474010 gs 1 := initial_cover _ _
theorem level2 : Covers 2474010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 2474010 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 2474010 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level13230 : Covers 2474010 gs 13230 :=
  enlarge_seeds (n:=49) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level145530 : Covers 2474010 gs 145530 :=
  enlarge_seeds (n:=11) (ws:=words13230) level13230 ok (by decide) (by decide) (by decide) step13230
theorem level2474010 : Covers 2474010 gs 2474010 :=
  enlarge_seeds (n:=17) (ws:=words145530) level145530 ok (by decide) (by decide) (by decide) step145530
theorem fallback : checkGen 2474010 433 = true := check_of_cover (by decide) level2474010
#print axioms fallback
end Q2474010
namespace Q2497110
abbrev gs := gensFor 2497110 433 2497110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2497110 gs 1 := initial_cover _ _
theorem level2 : Covers 2497110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2497110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2497110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2497110 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2497110 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 2497110 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2497110 : Covers 2497110 gs 2497110 :=
  enlarge_seeds (n:=47) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 2497110 433 = true := check_of_cover (by decide) level2497110
#print axioms fallback
end Q2497110
namespace Q2478630
abbrev gs := gensFor 2478630 433 2478630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2478630 gs 1 := initial_cover _ _
theorem level2 : Covers 2478630 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2478630 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2478630 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2478630 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2478630 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level66990 : Covers 2478630 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2478630 : Covers 2478630 gs 2478630 :=
  enlarge_seeds (n:=37) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) step66990
theorem fallback : checkGen 2478630 433 = true := check_of_cover (by decide) level2478630
#print axioms fallback
end Q2478630
namespace Q2459730
abbrev gs := gensFor 2459730 433 2459730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2459730 gs 1 := initial_cover _ _
theorem level2 : Covers 2459730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2459730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2459730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2459730 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2459730 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 2459730 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2459730 : Covers 2459730 gs 2459730 :=
  enlarge_seeds (n:=53) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 2459730 433 = true := check_of_cover (by decide) level2459730
#print axioms fallback
end Q2459730
namespace Q2522520
abbrev gs := gensFor 2522520 434 2522520
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2522520 gs 1 := initial_cover _ _
theorem level8 : Covers 2522520 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level72 : Covers 2522520 gs 72 :=
  enlarge_seeds (n:=9) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level360 : Covers 2522520 gs 360 :=
  enlarge_seeds (n:=5) (ws:=words72) level72 ok (by decide) (by decide) (by decide) step72
theorem level17640 : Covers 2522520 gs 17640 :=
  enlarge_seeds (n:=49) (ws:=words360) level360 ok (by decide) (by decide) (by decide) step360
theorem level194040 : Covers 2522520 gs 194040 :=
  enlarge_seeds (n:=11) (ws:=words17640) level17640 ok (by decide) (by decide) (by decide) step17640
theorem level2522520 : Covers 2522520 gs 2522520 :=
  enlarge_seeds (n:=13) (ws:=words194040) level194040 ok (by decide) (by decide) (by decide) step194040
theorem fallback : checkGen 2522520 434 = true := check_of_cover (by decide) level2522520
#print axioms fallback
end Q2522520
namespace Q2513280
abbrev gs := gensFor 2513280 434 2513280
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2513280 gs 1 := initial_cover _ _
theorem level128 : Covers 2513280 gs 128 :=
  enlarge_seeds (n:=128) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level384 : Covers 2513280 gs 384 :=
  enlarge_seeds (n:=3) (ws:=words128) level128 ok (by decide) (by decide) (by decide) step128
theorem level1920 : Covers 2513280 gs 1920 :=
  enlarge_seeds (n:=5) (ws:=words384) level384 ok (by decide) (by decide) (by decide) step384
theorem level13440 : Covers 2513280 gs 13440 :=
  enlarge_seeds (n:=7) (ws:=words1920) level1920 ok (by decide) (by decide) (by decide) step1920
theorem level147840 : Covers 2513280 gs 147840 :=
  enlarge_seeds (n:=11) (ws:=words13440) level13440 ok (by decide) (by decide) (by decide) step13440
theorem level2513280 : Covers 2513280 gs 2513280 :=
  enlarge_seeds (n:=17) (ws:=words147840) level147840 ok (by decide) (by decide) (by decide) step147840
theorem fallback : checkGen 2513280 434 = true := check_of_cover (by decide) level2513280
#print axioms fallback
end Q2513280
namespace Q2509710
abbrev gs := gensFor 2509710 434 2509710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2509710 gs 1 := initial_cover _ _
theorem level2 : Covers 2509710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2509710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2509710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2509710 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 2509710 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level67830 : Covers 2509710 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level2509710 : Covers 2509710 gs 2509710 :=
  enlarge_seeds (n:=37) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) step67830
theorem fallback : checkGen 2509710 434 = true := check_of_cover (by decide) level2509710
#print axioms fallback
end Q2509710
namespace Q2526810
abbrev gs := gensFor 2526810 434 2526810
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2526810 gs 1 := initial_cover _ _
theorem level2 : Covers 2526810 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2526810 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2526810 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 2526810 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 2526810 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level81510 : Covers 2526810 gs 81510 :=
  enlarge_seeds (n:=19) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level2526810 : Covers 2526810 gs 2526810 :=
  enlarge_seeds (n:=31) (ws:=words81510) level81510 ok (by decide) (by decide) (by decide) step81510
theorem fallback : checkGen 2526810 434 = true := check_of_cover (by decide) level2526810
#print axioms fallback
end Q2526810
namespace Q2552550
abbrev gs := gensFor 2552550 435 2552550
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2552550 gs 1 := initial_cover _ _
theorem level2 : Covers 2552550 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2552550 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 2552550 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 2552550 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 2552550 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level150150 : Covers 2552550 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem level2552550 : Covers 2552550 gs 2552550 :=
  enlarge_seeds (n:=17) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) step150150
theorem fallback : checkGen 2552550 435 = true := check_of_cover (by decide) level2552550
#print axioms fallback
end Q2552550
namespace Q2582580
abbrev gs := gensFor 2582580 435 2582580
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2582580 gs 1 := initial_cover _ _
theorem level4 : Covers 2582580 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2582580 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2582580 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2582580 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 2582580 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 2582580 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level2582580 : Covers 2582580 gs 2582580 :=
  enlarge_seeds (n:=43) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 2582580 435 = true := check_of_cover (by decide) level2582580
#print axioms fallback
end Q2582580
namespace Q2545620
abbrev gs := gensFor 2545620 435 2545620
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2545620 gs 1 := initial_cover _ _
theorem level4 : Covers 2545620 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2545620 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2545620 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2545620 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 2545620 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level87780 : Covers 2545620 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level2545620 : Covers 2545620 gs 2545620 :=
  enlarge_seeds (n:=29) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) step87780
theorem fallback : checkGen 2545620 435 = true := check_of_cover (by decide) level2545620
#print axioms fallback
end Q2545620
namespace Q2574390
abbrev gs := gensFor 2574390 435 2574390
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2574390 gs 1 := initial_cover _ _
theorem level2 : Covers 2574390 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2574390 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2574390 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2574390 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2574390 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level62790 : Covers 2574390 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2574390 : Covers 2574390 gs 2574390 :=
  enlarge_seeds (n:=41) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) step62790
theorem fallback : checkGen 2574390 435 = true := check_of_cover (by decide) level2574390
#print axioms fallback
end Q2574390
namespace Q2545410
abbrev gs := gensFor 2545410 435 2545410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2545410 gs 1 := initial_cover _ _
theorem level2 : Covers 2545410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2545410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2545410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2545410 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 2545410 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level82110 : Covers 2545410 gs 82110 :=
  enlarge_seeds (n:=23) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level2545410 : Covers 2545410 gs 2545410 :=
  enlarge_seeds (n:=31) (ws:=words82110) level82110 ok (by decide) (by decide) (by decide) step82110
theorem fallback : checkGen 2545410 435 = true := check_of_cover (by decide) level2545410
#print axioms fallback
end Q2545410
namespace Q2612610
abbrev gs := gensFor 2612610 436 2612610
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2612610 gs 1 := initial_cover _ _
theorem level2 : Covers 2612610 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 2612610 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 2612610 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 2612610 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 2612610 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 2612610 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level2612610 : Covers 2612610 gs 2612610 :=
  enlarge_seeds (n:=29) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 2612610 436 = true := check_of_cover (by decide) level2612610
#print axioms fallback
end Q2612610
namespace Q2589510
abbrev gs := gensFor 2589510 436 2589510
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2589510 gs 1 := initial_cover _ _
theorem level2 : Covers 2589510 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2589510 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2589510 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2589510 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2589510 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 2589510 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2589510 : Covers 2589510 gs 2589510 :=
  enlarge_seeds (n:=59) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 2589510 436 = true := check_of_cover (by decide) level2589510
#print axioms fallback
end Q2589510
namespace Q2624622
abbrev gs := gensFor 2624622 436 2624622
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2624622 gs 1 := initial_cover _ _
theorem level2 : Covers 2624622 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2624622 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level42 : Covers 2624622 gs 42 :=
  enlarge_seeds (n:=7) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level462 : Covers 2624622 gs 462 :=
  enlarge_seeds (n:=11) (ws:=words42) level42 ok (by decide) (by decide) (by decide) step42
theorem level6006 : Covers 2624622 gs 6006 :=
  enlarge_seeds (n:=13) (ws:=words462) level462 ok (by decide) (by decide) (by decide) step462
theorem level114114 : Covers 2624622 gs 114114 :=
  enlarge_seeds (n:=19) (ws:=words6006) level6006 ok (by decide) (by decide) (by decide) step6006
theorem level2624622 : Covers 2624622 gs 2624622 :=
  enlarge_seeds (n:=23) (ws:=words114114) level114114 ok (by decide) (by decide) (by decide) step114114
theorem fallback : checkGen 2624622 436 = true := check_of_cover (by decide) level2624622
#print axioms fallback
end Q2624622
namespace Q2672670
abbrev gs := gensFor 2672670 437 2672670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2672670 gs 1 := initial_cover _ _
theorem level2 : Covers 2672670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2672670 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2672670 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2672670 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2672670 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 2672670 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2672670 : Covers 2672670 gs 2672670 :=
  enlarge_seeds (n:=89) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 2672670 437 = true := check_of_cover (by decide) level2672670
#print axioms fallback
end Q2672670
namespace Q2642640
abbrev gs := gensFor 2642640 437 2642640
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2642640 gs 1 := initial_cover _ _
theorem level16 : Covers 2642640 gs 16 :=
  enlarge_seeds (n:=16) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level48 : Covers 2642640 gs 48 :=
  enlarge_seeds (n:=3) (ws:=words16) level16 ok (by decide) (by decide) (by decide) step16
theorem level240 : Covers 2642640 gs 240 :=
  enlarge_seeds (n:=5) (ws:=words48) level48 ok (by decide) (by decide) (by decide) step48
theorem level1680 : Covers 2642640 gs 1680 :=
  enlarge_seeds (n:=7) (ws:=words240) level240 ok (by decide) (by decide) (by decide) step240
theorem level203280 : Covers 2642640 gs 203280 :=
  enlarge_seeds (n:=121) (ws:=words1680) level1680 ok (by decide) (by decide) (by decide) step1680
theorem level2642640 : Covers 2642640 gs 2642640 :=
  enlarge_seeds (n:=13) (ws:=words203280) level203280 ok (by decide) (by decide) (by decide) step203280
theorem fallback : checkGen 2642640 437 = true := check_of_cover (by decide) level2642640
#print axioms fallback
end Q2642640
namespace Q2631090
abbrev gs := gensFor 2631090 437 2631090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2631090 gs 1 := initial_cover _ _
theorem level2 : Covers 2631090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2631090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2631090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2631090 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2631090 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 2631090 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2631090 : Covers 2631090 gs 2631090 :=
  enlarge_seeds (n:=67) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 2631090 437 = true := check_of_cover (by decide) level2631090
#print axioms fallback
end Q2631090
namespace Q2649570
abbrev gs := gensFor 2649570 437 2649570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2649570 gs 1 := initial_cover _ _
theorem level2 : Covers 2649570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2649570 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2649570 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2649570 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2649570 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level71610 : Covers 2649570 gs 71610 :=
  enlarge_seeds (n:=31) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2649570 : Covers 2649570 gs 2649570 :=
  enlarge_seeds (n:=37) (ws:=words71610) level71610 ok (by decide) (by decide) (by decide) step71610
theorem fallback : checkGen 2649570 437 = true := check_of_cover (by decide) level2649570
#print axioms fallback
end Q2649570
namespace Q2645370
abbrev gs := gensFor 2645370 437 2645370
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2645370 gs 1 := initial_cover _ _
theorem level2 : Covers 2645370 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 2645370 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 2645370 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 2645370 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level8190 : Covers 2645370 gs 8190 :=
  enlarge_seeds (n:=13) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level139230 : Covers 2645370 gs 139230 :=
  enlarge_seeds (n:=17) (ws:=words8190) level8190 ok (by decide) (by decide) (by decide) step8190
theorem level2645370 : Covers 2645370 gs 2645370 :=
  enlarge_seeds (n:=19) (ws:=words139230) level139230 ok (by decide) (by decide) (by decide) step139230
theorem fallback : checkGen 2645370 437 = true := check_of_cover (by decide) level2645370
#print axioms fallback
end Q2645370
namespace Q2661330
abbrev gs := gensFor 2661330 437 2661330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2661330 gs 1 := initial_cover _ _
theorem level2 : Covers 2661330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2661330 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2661330 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2661330 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3990 : Covers 2661330 gs 3990 :=
  enlarge_seeds (n:=19) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level91770 : Covers 2661330 gs 91770 :=
  enlarge_seeds (n:=23) (ws:=words3990) level3990 ok (by decide) (by decide) (by decide) step3990
theorem level2661330 : Covers 2661330 gs 2661330 :=
  enlarge_seeds (n:=29) (ws:=words91770) level91770 ok (by decide) (by decide) (by decide) step91770
theorem fallback : checkGen 2661330 437 = true := check_of_cover (by decide) level2661330
#print axioms fallback
end Q2661330
namespace Q2702700
abbrev gs := gensFor 2702700 438 2702700
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2702700 gs 1 := initial_cover _ _
theorem level4 : Covers 2702700 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level108 : Covers 2702700 gs 108 :=
  enlarge_seeds (n:=27) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level2700 : Covers 2702700 gs 2700 :=
  enlarge_seeds (n:=25) (ws:=words108) level108 ok (by decide) (by decide) (by decide) step108
theorem level18900 : Covers 2702700 gs 18900 :=
  enlarge_seeds (n:=7) (ws:=words2700) level2700 ok (by decide) (by decide) (by decide) step2700
theorem level207900 : Covers 2702700 gs 207900 :=
  enlarge_seeds (n:=11) (ws:=words18900) level18900 ok (by decide) (by decide) (by decide) step18900
theorem level2702700 : Covers 2702700 gs 2702700 :=
  enlarge_seeds (n:=13) (ws:=words207900) level207900 ok (by decide) (by decide) (by decide) step207900
theorem fallback : checkGen 2702700 438 = true := check_of_cover (by decide) level2702700
#print axioms fallback
end Q2702700
namespace Q2709630
abbrev gs := gensFor 2709630 438 2709630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2709630 gs 1 := initial_cover _ _
theorem level2 : Covers 2709630 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 2709630 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 2709630 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 2709630 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 2709630 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level117810 : Covers 2709630 gs 117810 :=
  enlarge_seeds (n:=17) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level2709630 : Covers 2709630 gs 2709630 :=
  enlarge_seeds (n:=23) (ws:=words117810) level117810 ok (by decide) (by decide) (by decide) step117810
theorem fallback : checkGen 2709630 438 = true := check_of_cover (by decide) level2709630
#print axioms fallback
end Q2709630
namespace Q2721180
abbrev gs := gensFor 2721180 438 2721180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2721180 gs 1 := initial_cover _ _
theorem level4 : Covers 2721180 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2721180 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2721180 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2721180 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 2721180 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level87780 : Covers 2721180 gs 87780 :=
  enlarge_seeds (n:=19) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level2721180 : Covers 2721180 gs 2721180 :=
  enlarge_seeds (n:=31) (ws:=words87780) level87780 ok (by decide) (by decide) (by decide) step87780
theorem fallback : checkGen 2721180 438 = true := check_of_cover (by decide) level2721180
#print axioms fallback
end Q2721180
namespace Q2677290
abbrev gs := gensFor 2677290 438 2677290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2677290 gs 1 := initial_cover _ _
theorem level2 : Covers 2677290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2677290 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2677290 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2677290 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2677290 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 2677290 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2677290 : Covers 2677290 gs 2677290 :=
  enlarge_seeds (n:=61) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 2677290 438 = true := check_of_cover (by decide) level2677290
#print axioms fallback
end Q2677290
namespace Q2691780
abbrev gs := gensFor 2691780 438 2691780
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2691780 gs 1 := initial_cover _ _
theorem level4 : Covers 2691780 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2691780 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2691780 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2691780 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 2691780 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level92820 : Covers 2691780 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level2691780 : Covers 2691780 gs 2691780 :=
  enlarge_seeds (n:=29) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) step92820
theorem fallback : checkGen 2691780 438 = true := check_of_cover (by decide) level2691780
#print axioms fallback
end Q2691780
namespace Q2699970
abbrev gs := gensFor 2699970 438 2699970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2699970 gs 1 := initial_cover _ _
theorem level2 : Covers 2699970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2699970 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2699970 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2699970 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2699970 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level62790 : Covers 2699970 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2699970 : Covers 2699970 gs 2699970 :=
  enlarge_seeds (n:=43) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) step62790
theorem fallback : checkGen 2699970 438 = true := check_of_cover (by decide) level2699970
#print axioms fallback
end Q2699970
namespace Q2698410
abbrev gs := gensFor 2698410 438 2698410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2698410 gs 1 := initial_cover _ _
theorem level2 : Covers 2698410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2698410 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2698410 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 2698410 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 2698410 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level72930 : Covers 2698410 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level2698410 : Covers 2698410 gs 2698410 :=
  enlarge_seeds (n:=37) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) step72930
theorem fallback : checkGen 2698410 438 = true := check_of_cover (by decide) level2698410
#print axioms fallback
end Q2698410
namespace Q2762760
abbrev gs := gensFor 2762760 439 2762760
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2762760 gs 1 := initial_cover _ _
theorem level8 : Covers 2762760 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 2762760 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 2762760 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 2762760 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 2762760 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level120120 : Covers 2762760 gs 120120 :=
  enlarge_seeds (n:=13) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level2762760 : Covers 2762760 gs 2762760 :=
  enlarge_seeds (n:=23) (ws:=words120120) level120120 ok (by decide) (by decide) (by decide) step120120
theorem fallback : checkGen 2762760 439 = true := check_of_cover (by decide) level2762760
#print axioms fallback
end Q2762760
namespace Q2732730
abbrev gs := gensFor 2732730 439 2732730
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2732730 gs 1 := initial_cover _ _
theorem level2 : Covers 2732730 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2732730 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2732730 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1470 : Covers 2732730 gs 1470 :=
  enlarge_seeds (n:=49) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level16170 : Covers 2732730 gs 16170 :=
  enlarge_seeds (n:=11) (ws:=words1470) level1470 ok (by decide) (by decide) (by decide) step1470
theorem level2732730 : Covers 2732730 gs 2732730 :=
  enlarge_seeds (n:=169) (ws:=words16170) level16170 ok (by decide) (by decide) (by decide) step16170
theorem fallback : checkGen 2732730 439 = true := check_of_cover (by decide) level2732730
#print axioms fallback
end Q2732730
namespace Q2746590
abbrev gs := gensFor 2746590 439 2746590
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2746590 gs 1 := initial_cover _ _
theorem level2 : Covers 2746590 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2746590 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2746590 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2746590 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2746590 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level66990 : Covers 2746590 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2746590 : Covers 2746590 gs 2746590 :=
  enlarge_seeds (n:=41) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) step66990
theorem fallback : checkGen 2746590 439 = true := check_of_cover (by decide) level2746590
#print axioms fallback
end Q2746590
namespace Q2738190
abbrev gs := gensFor 2738190 439 2738190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2738190 gs 1 := initial_cover _ _
theorem level2 : Covers 2738190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2738190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2738190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2738190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2738190 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 2738190 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2738190 : Covers 2738190 gs 2738190 :=
  enlarge_seeds (n:=59) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 2738190 439 = true := check_of_cover (by decide) level2738190
#print axioms fallback
end Q2738190
namespace Q2749110
abbrev gs := gensFor 2749110 439 2749110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2749110 gs 1 := initial_cover _ _
theorem level2 : Covers 2749110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2749110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2749110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2749110 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2749110 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 2749110 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2749110 : Covers 2749110 gs 2749110 :=
  enlarge_seeds (n:=53) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 2749110 439 = true := check_of_cover (by decide) level2749110
#print axioms fallback
end Q2749110
namespace Q2792790
abbrev gs := gensFor 2792790 440 2792790
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2792790 gs 1 := initial_cover _ _
theorem level2 : Covers 2792790 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 2792790 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 2792790 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 2792790 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 2792790 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level90090 : Covers 2792790 gs 90090 :=
  enlarge_seeds (n:=13) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level2792790 : Covers 2792790 gs 2792790 :=
  enlarge_seeds (n:=31) (ws:=words90090) level90090 ok (by decide) (by decide) (by decide) step90090
theorem fallback : checkGen 2792790 440 = true := check_of_cover (by decide) level2792790
#print axioms fallback
end Q2792790
namespace Q2788170
abbrev gs := gensFor 2788170 440 2788170
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2788170 gs 1 := initial_cover _ _
theorem level2 : Covers 2788170 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2788170 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2788170 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2788170 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2788170 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 2788170 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2788170 : Covers 2788170 gs 2788170 :=
  enlarge_seeds (n:=71) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 2788170 440 = true := check_of_cover (by decide) level2788170
#print axioms fallback
end Q2788170
namespace Q2815890
abbrev gs := gensFor 2815890 440 2815890
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2815890 gs 1 := initial_cover _ _
theorem level2 : Covers 2815890 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2815890 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2815890 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2815890 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2815890 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 2815890 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2815890 : Covers 2815890 gs 2815890 :=
  enlarge_seeds (n:=53) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 2815890 440 = true := check_of_cover (by decide) level2815890
#print axioms fallback
end Q2815890
namespace Q2781030
abbrev gs := gensFor 2781030 440 2781030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2781030 gs 1 := initial_cover _ _
theorem level2 : Covers 2781030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2781030 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2781030 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2781030 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 2781030 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level67830 : Covers 2781030 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level2781030 : Covers 2781030 gs 2781030 :=
  enlarge_seeds (n:=41) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) step67830
theorem fallback : checkGen 2781030 440 = true := check_of_cover (by decide) level2781030
#print axioms fallback
end Q2781030
namespace Q2771340
abbrev gs := gensFor 2771340 440 2771340
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2771340 gs 1 := initial_cover _ _
theorem level4 : Covers 2771340 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2771340 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2771340 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level660 : Covers 2771340 gs 660 :=
  enlarge_seeds (n:=11) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level8580 : Covers 2771340 gs 8580 :=
  enlarge_seeds (n:=13) (ws:=words660) level660 ok (by decide) (by decide) (by decide) step660
theorem level145860 : Covers 2771340 gs 145860 :=
  enlarge_seeds (n:=17) (ws:=words8580) level8580 ok (by decide) (by decide) (by decide) step8580
theorem level2771340 : Covers 2771340 gs 2771340 :=
  enlarge_seeds (n:=19) (ws:=words145860) level145860 ok (by decide) (by decide) (by decide) step145860
theorem fallback : checkGen 2771340 440 = true := check_of_cover (by decide) level2771340
#print axioms fallback
end Q2771340
namespace Q2852850
abbrev gs := gensFor 2852850 441 2852850
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2852850 gs 1 := initial_cover _ _
theorem level2 : Covers 2852850 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2852850 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level150 : Covers 2852850 gs 150 :=
  enlarge_seeds (n:=25) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level1050 : Covers 2852850 gs 1050 :=
  enlarge_seeds (n:=7) (ws:=words150) level150 ok (by decide) (by decide) (by decide) step150
theorem level11550 : Covers 2852850 gs 11550 :=
  enlarge_seeds (n:=11) (ws:=words1050) level1050 ok (by decide) (by decide) (by decide) step1050
theorem level150150 : Covers 2852850 gs 150150 :=
  enlarge_seeds (n:=13) (ws:=words11550) level11550 ok (by decide) (by decide) (by decide) step11550
theorem level2852850 : Covers 2852850 gs 2852850 :=
  enlarge_seeds (n:=19) (ws:=words150150) level150150 ok (by decide) (by decide) (by decide) step150150
theorem fallback : checkGen 2852850 441 = true := check_of_cover (by decide) level2852850
#print axioms fallback
end Q2852850
namespace Q2822820
abbrev gs := gensFor 2822820 441 2822820
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2822820 gs 1 := initial_cover _ _
theorem level4 : Covers 2822820 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2822820 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2822820 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2822820 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 2822820 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level60060 : Covers 2822820 gs 60060 :=
  enlarge_seeds (n:=13) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level2822820 : Covers 2822820 gs 2822820 :=
  enlarge_seeds (n:=47) (ws:=words60060) level60060 ok (by decide) (by decide) (by decide) step60060
theorem fallback : checkGen 2822820 441 = true := check_of_cover (by decide) level2822820
#print axioms fallback
end Q2822820
namespace Q2831010
abbrev gs := gensFor 2831010 441 2831010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2831010 gs 1 := initial_cover _ _
theorem level2 : Covers 2831010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2831010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2831010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2831010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2831010 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 2831010 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2831010 : Covers 2831010 gs 2831010 :=
  enlarge_seeds (n:=61) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 2831010 441 = true := check_of_cover (by decide) level2831010
#print axioms fallback
end Q2831010
namespace Q2844870
abbrev gs := gensFor 2844870 441 2844870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2844870 gs 1 := initial_cover _ _
theorem level2 : Covers 2844870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2844870 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2844870 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2844870 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3990 : Covers 2844870 gs 3990 :=
  enlarge_seeds (n:=19) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level91770 : Covers 2844870 gs 91770 :=
  enlarge_seeds (n:=23) (ws:=words3990) level3990 ok (by decide) (by decide) (by decide) step3990
theorem level2844870 : Covers 2844870 gs 2844870 :=
  enlarge_seeds (n:=31) (ws:=words91770) level91770 ok (by decide) (by decide) (by decide) step91770
theorem fallback : checkGen 2844870 441 = true := check_of_cover (by decide) level2844870
#print axioms fallback
end Q2844870
namespace Q2882880
abbrev gs := gensFor 2882880 442 2882880
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2882880 gs 1 := initial_cover _ _
theorem level64 : Covers 2882880 gs 64 :=
  enlarge_seeds (n:=64) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level576 : Covers 2882880 gs 576 :=
  enlarge_seeds (n:=9) (ws:=words64) level64 ok (by decide) (by decide) (by decide) step64
theorem level2880 : Covers 2882880 gs 2880 :=
  enlarge_seeds (n:=5) (ws:=words576) level576 ok (by decide) (by decide) (by decide) step576
theorem level20160 : Covers 2882880 gs 20160 :=
  enlarge_seeds (n:=7) (ws:=words2880) level2880 ok (by decide) (by decide) (by decide) step2880
theorem level221760 : Covers 2882880 gs 221760 :=
  enlarge_seeds (n:=11) (ws:=words20160) level20160 ok (by decide) (by decide) (by decide) step20160
theorem level2882880 : Covers 2882880 gs 2882880 :=
  enlarge_seeds (n:=13) (ws:=words221760) level221760 ok (by decide) (by decide) (by decide) step221760
theorem fallback : checkGen 2882880 442 = true := check_of_cover (by decide) level2882880
#print axioms fallback
end Q2882880
namespace Q2905980
abbrev gs := gensFor 2905980 442 2905980
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2905980 gs 1 := initial_cover _ _
theorem level4 : Covers 2905980 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2905980 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2905980 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2905980 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 2905980 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level78540 : Covers 2905980 gs 78540 :=
  enlarge_seeds (n:=17) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level2905980 : Covers 2905980 gs 2905980 :=
  enlarge_seeds (n:=37) (ws:=words78540) level78540 ok (by decide) (by decide) (by decide) step78540
theorem fallback : checkGen 2905980 442 = true := check_of_cover (by decide) level2905980
#print axioms fallback
end Q2905980
namespace Q2866710
abbrev gs := gensFor 2866710 442 2866710
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2866710 gs 1 := initial_cover _ _
theorem level2 : Covers 2866710 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2866710 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2866710 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2866710 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2866710 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 2866710 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2866710 : Covers 2866710 gs 2866710 :=
  enlarge_seeds (n:=73) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 2866710 442 = true := check_of_cover (by decide) level2866710
#print axioms fallback
end Q2866710
namespace Q2880570
abbrev gs := gensFor 2880570 442 2880570
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2880570 gs 1 := initial_cover _ _
theorem level2 : Covers 2880570 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2880570 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2880570 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2880570 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2880570 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level66990 : Covers 2880570 gs 66990 :=
  enlarge_seeds (n:=29) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2880570 : Covers 2880570 gs 2880570 :=
  enlarge_seeds (n:=43) (ws:=words66990) level66990 ok (by decide) (by decide) (by decide) step66990
theorem fallback : checkGen 2880570 442 = true := check_of_cover (by decide) level2880570
#print axioms fallback
end Q2880570
namespace Q2877420
abbrev gs := gensFor 2877420 442 2877420
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2877420 gs 1 := initial_cover _ _
theorem level4 : Covers 2877420 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2877420 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2877420 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 2877420 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 2877420 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level92820 : Covers 2877420 gs 92820 :=
  enlarge_seeds (n:=17) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level2877420 : Covers 2877420 gs 2877420 :=
  enlarge_seeds (n:=31) (ws:=words92820) level92820 ok (by decide) (by decide) (by decide) step92820
theorem fallback : checkGen 2877420 442 = true := check_of_cover (by decide) level2877420
#print axioms fallback
end Q2877420
namespace Q2861430
abbrev gs := gensFor 2861430 442 2861430
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2861430 gs 1 := initial_cover _ _
theorem level2 : Covers 2861430 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2861430 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2861430 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 2861430 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 2861430 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level98670 : Covers 2861430 gs 98670 :=
  enlarge_seeds (n:=23) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level2861430 : Covers 2861430 gs 2861430 :=
  enlarge_seeds (n:=29) (ws:=words98670) level98670 ok (by decide) (by decide) (by decide) step98670
theorem fallback : checkGen 2861430 442 = true := check_of_cover (by decide) level2861430
#print axioms fallback
end Q2861430
namespace Q2897310
abbrev gs := gensFor 2897310 442 2897310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2897310 gs 1 := initial_cover _ _
theorem level2 : Covers 2897310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2897310 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2897310 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level390 : Covers 2897310 gs 390 :=
  enlarge_seeds (n:=13) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level6630 : Covers 2897310 gs 6630 :=
  enlarge_seeds (n:=17) (ws:=words390) level390 ok (by decide) (by decide) (by decide) step390
theorem level125970 : Covers 2897310 gs 125970 :=
  enlarge_seeds (n:=19) (ws:=words6630) level6630 ok (by decide) (by decide) (by decide) step6630
theorem level2897310 : Covers 2897310 gs 2897310 :=
  enlarge_seeds (n:=23) (ws:=words125970) level125970 ok (by decide) (by decide) (by decide) step125970
theorem fallback : checkGen 2897310 442 = true := check_of_cover (by decide) level2897310
#print axioms fallback
end Q2897310
namespace Q2912910
abbrev gs := gensFor 2912910 443 2912910
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2912910 gs 1 := initial_cover _ _
theorem level2 : Covers 2912910 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2912910 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2912910 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2912910 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2912910 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 2912910 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2912910 : Covers 2912910 gs 2912910 :=
  enlarge_seeds (n:=97) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 2912910 443 = true := check_of_cover (by decide) level2912910
#print axioms fallback
end Q2912910
namespace Q2942940
abbrev gs := gensFor 2942940 443 2942940
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2942940 gs 1 := initial_cover _ _
theorem level4 : Covers 2942940 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 2942940 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 2942940 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level20580 : Covers 2942940 gs 20580 :=
  enlarge_seeds (n:=343) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level226380 : Covers 2942940 gs 226380 :=
  enlarge_seeds (n:=11) (ws:=words20580) level20580 ok (by decide) (by decide) (by decide) step20580
theorem level2942940 : Covers 2942940 gs 2942940 :=
  enlarge_seeds (n:=13) (ws:=words226380) level226380 ok (by decide) (by decide) (by decide) step226380
theorem fallback : checkGen 2942940 443 = true := check_of_cover (by decide) level2942940
#print axioms fallback
end Q2942940
namespace Q2940630
abbrev gs := gensFor 2940630 443 2940630
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2940630 gs 1 := initial_cover _ _
theorem level2 : Covers 2940630 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2940630 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2940630 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2940630 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2940630 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 2940630 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2940630 : Covers 2940630 gs 2940630 :=
  enlarge_seeds (n:=67) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 2940630 443 = true := check_of_cover (by decide) level2940630
#print axioms fallback
end Q2940630
namespace Q2936010
abbrev gs := gensFor 2936010 443 2936010
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2936010 gs 1 := initial_cover _ _
theorem level2 : Covers 2936010 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2936010 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2936010 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2936010 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 2936010 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level71610 : Covers 2936010 gs 71610 :=
  enlarge_seeds (n:=31) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level2936010 : Covers 2936010 gs 2936010 :=
  enlarge_seeds (n:=41) (ws:=words71610) level71610 ok (by decide) (by decide) (by decide) step71610
theorem fallback : checkGen 2936010 443 = true := check_of_cover (by decide) level2936010
#print axioms fallback
end Q2936010
namespace Q2951130
abbrev gs := gensFor 2951130 443 2951130
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2951130 gs 1 := initial_cover _ _
theorem level2 : Covers 2951130 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2951130 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2951130 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2951130 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2951130 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level62790 : Covers 2951130 gs 62790 :=
  enlarge_seeds (n:=23) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2951130 : Covers 2951130 gs 2951130 :=
  enlarge_seeds (n:=47) (ws:=words62790) level62790 ok (by decide) (by decide) (by decide) step62790
theorem fallback : checkGen 2951130 443 = true := check_of_cover (by decide) level2951130
#print axioms fallback
end Q2951130
namespace Q2929290
abbrev gs := gensFor 2929290 443 2929290
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2929290 gs 1 := initial_cover _ _
theorem level2 : Covers 2929290 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2929290 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2929290 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2929290 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 2929290 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level79170 : Covers 2929290 gs 79170 :=
  enlarge_seeds (n:=29) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level2929290 : Covers 2929290 gs 2929290 :=
  enlarge_seeds (n:=37) (ws:=words79170) level79170 ok (by decide) (by decide) (by decide) step79170
theorem fallback : checkGen 2929290 443 = true := check_of_cover (by decide) level2929290
#print axioms fallback
end Q2929290
namespace Q2916690
abbrev gs := gensFor 2916690 443 2916690
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2916690 gs 1 := initial_cover _ _
theorem level2 : Covers 2916690 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2916690 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2916690 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 2916690 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 2916690 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level67830 : Covers 2916690 gs 67830 :=
  enlarge_seeds (n:=19) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level2916690 : Covers 2916690 gs 2916690 :=
  enlarge_seeds (n:=43) (ws:=words67830) level67830 ok (by decide) (by decide) (by decide) step67830
theorem fallback : checkGen 2916690 443 = true := check_of_cover (by decide) level2916690
#print axioms fallback
end Q2916690
namespace Q2972970
abbrev gs := gensFor 2972970 444 2972970
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2972970 gs 1 := initial_cover _ _
theorem level2 : Covers 2972970 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level54 : Covers 2972970 gs 54 :=
  enlarge_seeds (n:=27) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level270 : Covers 2972970 gs 270 :=
  enlarge_seeds (n:=5) (ws:=words54) level54 ok (by decide) (by decide) (by decide) step54
theorem level1890 : Covers 2972970 gs 1890 :=
  enlarge_seeds (n:=7) (ws:=words270) level270 ok (by decide) (by decide) (by decide) step270
theorem level228690 : Covers 2972970 gs 228690 :=
  enlarge_seeds (n:=121) (ws:=words1890) level1890 ok (by decide) (by decide) (by decide) step1890
theorem level2972970 : Covers 2972970 gs 2972970 :=
  enlarge_seeds (n:=13) (ws:=words228690) level228690 ok (by decide) (by decide) (by decide) step228690
theorem fallback : checkGen 2972970 444 = true := check_of_cover (by decide) level2972970
#print axioms fallback
end Q2972970
namespace Q3003000
abbrev gs := gensFor 3003000 444 3003000
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3003000 gs 1 := initial_cover _ _
theorem level8 : Covers 3003000 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 3003000 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level3000 : Covers 3003000 gs 3000 :=
  enlarge_seeds (n:=125) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level21000 : Covers 3003000 gs 21000 :=
  enlarge_seeds (n:=7) (ws:=words3000) level3000 ok (by decide) (by decide) (by decide) step3000
theorem level231000 : Covers 3003000 gs 231000 :=
  enlarge_seeds (n:=11) (ws:=words21000) level21000 ok (by decide) (by decide) (by decide) step21000
theorem level3003000 : Covers 3003000 gs 3003000 :=
  enlarge_seeds (n:=13) (ws:=words231000) level231000 ok (by decide) (by decide) (by decide) step231000
theorem fallback : checkGen 3003000 444 = true := check_of_cover (by decide) level3003000
#print axioms fallback
end Q3003000
namespace Q2984520
abbrev gs := gensFor 2984520 444 2984520
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2984520 gs 1 := initial_cover _ _
theorem level8 : Covers 2984520 gs 8 :=
  enlarge_seeds (n:=8) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level24 : Covers 2984520 gs 24 :=
  enlarge_seeds (n:=3) (ws:=words8) level8 ok (by decide) (by decide) (by decide) step8
theorem level120 : Covers 2984520 gs 120 :=
  enlarge_seeds (n:=5) (ws:=words24) level24 ok (by decide) (by decide) (by decide) step24
theorem level840 : Covers 2984520 gs 840 :=
  enlarge_seeds (n:=7) (ws:=words120) level120 ok (by decide) (by decide) (by decide) step120
theorem level9240 : Covers 2984520 gs 9240 :=
  enlarge_seeds (n:=11) (ws:=words840) level840 ok (by decide) (by decide) (by decide) step840
theorem level157080 : Covers 2984520 gs 157080 :=
  enlarge_seeds (n:=17) (ws:=words9240) level9240 ok (by decide) (by decide) (by decide) step9240
theorem level2984520 : Covers 2984520 gs 2984520 :=
  enlarge_seeds (n:=19) (ws:=words157080) level157080 ok (by decide) (by decide) (by decide) step157080
theorem fallback : checkGen 2984520 444 = true := check_of_cover (by decide) level2984520
#print axioms fallback
end Q2984520
namespace Q3008460
abbrev gs := gensFor 3008460 444 3008460
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3008460 gs 1 := initial_cover _ _
theorem level4 : Covers 3008460 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3008460 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3008460 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3008460 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level5460 : Covers 3008460 gs 5460 :=
  enlarge_seeds (n:=13) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level103740 : Covers 3008460 gs 103740 :=
  enlarge_seeds (n:=19) (ws:=words5460) level5460 ok (by decide) (by decide) (by decide) step5460
theorem level3008460 : Covers 3008460 gs 3008460 :=
  enlarge_seeds (n:=29) (ws:=words103740) level103740 ok (by decide) (by decide) (by decide) step103740
theorem fallback : checkGen 3008460 444 = true := check_of_cover (by decide) level3008460
#print axioms fallback
end Q3008460
namespace Q2990130
abbrev gs := gensFor 2990130 444 2990130
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2990130 gs 1 := initial_cover _ _
theorem level2 : Covers 2990130 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2990130 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 2990130 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 2990130 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 2990130 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level72930 : Covers 2990130 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level2990130 : Covers 2990130 gs 2990130 :=
  enlarge_seeds (n:=41) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) step72930
theorem fallback : checkGen 2990130 444 = true := check_of_cover (by decide) level2990130
#print axioms fallback
end Q2990130
namespace Q2960958
abbrev gs := gensFor 2960958 444 2960958
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 2960958 gs 1 := initial_cover _ _
theorem level2 : Covers 2960958 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 2960958 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level42 : Covers 2960958 gs 42 :=
  enlarge_seeds (n:=7) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level462 : Covers 2960958 gs 462 :=
  enlarge_seeds (n:=11) (ws:=words42) level42 ok (by decide) (by decide) (by decide) step42
theorem level6006 : Covers 2960958 gs 6006 :=
  enlarge_seeds (n:=13) (ws:=words462) level462 ok (by decide) (by decide) (by decide) step462
theorem level102102 : Covers 2960958 gs 102102 :=
  enlarge_seeds (n:=17) (ws:=words6006) level6006 ok (by decide) (by decide) (by decide) step6006
theorem level2960958 : Covers 2960958 gs 2960958 :=
  enlarge_seeds (n:=29) (ws:=words102102) level102102 ok (by decide) (by decide) (by decide) step102102
theorem fallback : checkGen 2960958 444 = true := check_of_cover (by decide) level2960958
#print axioms fallback
end Q2960958
namespace Q3033030
abbrev gs := gensFor 3033030 445 3033030
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3033030 gs 1 := initial_cover _ _
theorem level2 : Covers 3033030 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3033030 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3033030 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3033030 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3033030 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 3033030 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3033030 : Covers 3033030 gs 3033030 :=
  enlarge_seeds (n:=101) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 3033030 445 = true := check_of_cover (by decide) level3033030
#print axioms fallback
end Q3033030
namespace Q3028410
abbrev gs := gensFor 3028410 445 3028410
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3028410 gs 1 := initial_cover _ _
theorem level2 : Covers 3028410 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level18 : Covers 3028410 gs 18 :=
  enlarge_seeds (n:=9) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level90 : Covers 3028410 gs 90 :=
  enlarge_seeds (n:=5) (ws:=words18) level18 ok (by decide) (by decide) (by decide) step18
theorem level630 : Covers 3028410 gs 630 :=
  enlarge_seeds (n:=7) (ws:=words90) level90 ok (by decide) (by decide) (by decide) step90
theorem level6930 : Covers 3028410 gs 6930 :=
  enlarge_seeds (n:=11) (ws:=words630) level630 ok (by decide) (by decide) (by decide) step630
theorem level131670 : Covers 3028410 gs 131670 :=
  enlarge_seeds (n:=19) (ws:=words6930) level6930 ok (by decide) (by decide) (by decide) step6930
theorem level3028410 : Covers 3028410 gs 3028410 :=
  enlarge_seeds (n:=23) (ws:=words131670) level131670 ok (by decide) (by decide) (by decide) step131670
theorem fallback : checkGen 3028410 445 = true := check_of_cover (by decide) level3028410
#print axioms fallback
end Q3028410
namespace Q3060330
abbrev gs := gensFor 3060330 445 3060330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3060330 gs 1 := initial_cover _ _
theorem level2 : Covers 3060330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3060330 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3060330 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3060330 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3060330 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level51870 : Covers 3060330 gs 51870 :=
  enlarge_seeds (n:=19) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3060330 : Covers 3060330 gs 3060330 :=
  enlarge_seeds (n:=59) (ws:=words51870) level51870 ok (by decide) (by decide) (by decide) step51870
theorem fallback : checkGen 3060330 445 = true := check_of_cover (by decide) level3060330
#print axioms fallback
end Q3060330
namespace Q3038070
abbrev gs := gensFor 3038070 445 3038070
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3038070 gs 1 := initial_cover _ _
theorem level2 : Covers 3038070 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3038070 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3038070 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3038070 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level3570 : Covers 3038070 gs 3570 :=
  enlarge_seeds (n:=17) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level82110 : Covers 3038070 gs 82110 :=
  enlarge_seeds (n:=23) (ws:=words3570) level3570 ok (by decide) (by decide) (by decide) step3570
theorem level3038070 : Covers 3038070 gs 3038070 :=
  enlarge_seeds (n:=37) (ws:=words82110) level82110 ok (by decide) (by decide) (by decide) step82110
theorem fallback : checkGen 3038070 445 = true := check_of_cover (by decide) level3038070
#print axioms fallback
end Q3038070
namespace Q3015870
abbrev gs := gensFor 3015870 445 3015870
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3015870 gs 1 := initial_cover _ _
theorem level2 : Covers 3015870 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3015870 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3015870 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 3015870 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 3015870 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level81510 : Covers 3015870 gs 81510 :=
  enlarge_seeds (n:=19) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level3015870 : Covers 3015870 gs 3015870 :=
  enlarge_seeds (n:=37) (ws:=words81510) level81510 ok (by decide) (by decide) (by decide) step81510
theorem fallback : checkGen 3015870 445 = true := check_of_cover (by decide) level3015870
#print axioms fallback
end Q3015870
namespace Q3058770
abbrev gs := gensFor 3058770 445 3058770
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3058770 gs 1 := initial_cover _ _
theorem level2 : Covers 3058770 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3058770 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3058770 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 3058770 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 3058770 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level98670 : Covers 3058770 gs 98670 :=
  enlarge_seeds (n:=23) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level3058770 : Covers 3058770 gs 3058770 :=
  enlarge_seeds (n:=31) (ws:=words98670) level98670 ok (by decide) (by decide) (by decide) step98670
theorem fallback : checkGen 3058770 445 = true := check_of_cover (by decide) level3058770
#print axioms fallback
end Q3058770
namespace Q3063060
abbrev gs := gensFor 3063060 446 3063060
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3063060 gs 1 := initial_cover _ _
theorem level4 : Covers 3063060 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level36 : Covers 3063060 gs 36 :=
  enlarge_seeds (n:=9) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level180 : Covers 3063060 gs 180 :=
  enlarge_seeds (n:=5) (ws:=words36) level36 ok (by decide) (by decide) (by decide) step36
theorem level1260 : Covers 3063060 gs 1260 :=
  enlarge_seeds (n:=7) (ws:=words180) level180 ok (by decide) (by decide) (by decide) step180
theorem level13860 : Covers 3063060 gs 13860 :=
  enlarge_seeds (n:=11) (ws:=words1260) level1260 ok (by decide) (by decide) (by decide) step1260
theorem level180180 : Covers 3063060 gs 180180 :=
  enlarge_seeds (n:=13) (ws:=words13860) level13860 ok (by decide) (by decide) (by decide) step13860
theorem level3063060 : Covers 3063060 gs 3063060 :=
  enlarge_seeds (n:=17) (ws:=words180180) level180180 ok (by decide) (by decide) (by decide) step180180
theorem fallback : checkGen 3063060 446 = true := check_of_cover (by decide) level3063060
#print axioms fallback
end Q3063060
namespace Q3093090
abbrev gs := gensFor 3093090 446 3093090
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3093090 gs 1 := initial_cover _ _
theorem level2 : Covers 3093090 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3093090 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3093090 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3093090 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3093090 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level30030 : Covers 3093090 gs 30030 :=
  enlarge_seeds (n:=13) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3093090 : Covers 3093090 gs 3093090 :=
  enlarge_seeds (n:=103) (ws:=words30030) level30030 ok (by decide) (by decide) (by decide) step30030
theorem fallback : checkGen 3093090 446 = true := check_of_cover (by decide) level3093090
#print axioms fallback
end Q3093090
namespace Q3102330
abbrev gs := gensFor 3102330 446 3102330
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3102330 gs 1 := initial_cover _ _
theorem level2 : Covers 3102330 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3102330 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3102330 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3102330 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3102330 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level39270 : Covers 3102330 gs 39270 :=
  enlarge_seeds (n:=17) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3102330 : Covers 3102330 gs 3102330 :=
  enlarge_seeds (n:=79) (ws:=words39270) level39270 ok (by decide) (by decide) (by decide) step39270
theorem fallback : checkGen 3102330 446 = true := check_of_cover (by decide) level3102330
#print axioms fallback
end Q3102330
namespace Q3081540
abbrev gs := gensFor 3081540 446 3081540
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3081540 gs 1 := initial_cover _ _
theorem level4 : Covers 3081540 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3081540 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3081540 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3081540 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level4620 : Covers 3081540 gs 4620 :=
  enlarge_seeds (n:=11) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level106260 : Covers 3081540 gs 106260 :=
  enlarge_seeds (n:=23) (ws:=words4620) level4620 ok (by decide) (by decide) (by decide) step4620
theorem level3081540 : Covers 3081540 gs 3081540 :=
  enlarge_seeds (n:=29) (ws:=words106260) level106260 ok (by decide) (by decide) (by decide) step106260
theorem fallback : checkGen 3081540 446 = true := check_of_cover (by decide) level3081540
#print axioms fallback
end Q3081540
namespace Q3079230
abbrev gs := gensFor 3079230 446 3079230
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3079230 gs 1 := initial_cover _ _
theorem level2 : Covers 3079230 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3079230 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3079230 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3079230 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3079230 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level71610 : Covers 3079230 gs 71610 :=
  enlarge_seeds (n:=31) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3079230 : Covers 3079230 gs 3079230 :=
  enlarge_seeds (n:=43) (ws:=words71610) level71610 ok (by decide) (by decide) (by decide) step71610
theorem fallback : checkGen 3079230 446 = true := check_of_cover (by decide) level3079230
#print axioms fallback
end Q3079230
namespace Q3109470
abbrev gs := gensFor 3109470 446 3109470
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3109470 gs 1 := initial_cover _ _
theorem level2 : Covers 3109470 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3109470 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3109470 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3109470 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3109470 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level46410 : Covers 3109470 gs 46410 :=
  enlarge_seeds (n:=17) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3109470 : Covers 3109470 gs 3109470 :=
  enlarge_seeds (n:=67) (ws:=words46410) level46410 ok (by decide) (by decide) (by decide) step46410
theorem fallback : checkGen 3109470 446 = true := check_of_cover (by decide) level3109470
#print axioms fallback
end Q3109470
namespace Q3091110
abbrev gs := gensFor 3091110 446 3091110
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3091110 gs 1 := initial_cover _ _
theorem level2 : Covers 3091110 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3091110 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3091110 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 3091110 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level5610 : Covers 3091110 gs 5610 :=
  enlarge_seeds (n:=17) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level106590 : Covers 3091110 gs 106590 :=
  enlarge_seeds (n:=19) (ws:=words5610) level5610 ok (by decide) (by decide) (by decide) step5610
theorem level3091110 : Covers 3091110 gs 3091110 :=
  enlarge_seeds (n:=29) (ws:=words106590) level106590 ok (by decide) (by decide) (by decide) step106590
theorem fallback : checkGen 3091110 446 = true := check_of_cover (by decide) level3091110
#print axioms fallback
end Q3091110
namespace Q3116190
abbrev gs := gensFor 3116190 447 3116190
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3116190 gs 1 := initial_cover _ _
theorem level2 : Covers 3116190 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3116190 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3116190 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3116190 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3116190 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level43890 : Covers 3116190 gs 43890 :=
  enlarge_seeds (n:=19) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3116190 : Covers 3116190 gs 3116190 :=
  enlarge_seeds (n:=71) (ws:=words43890) level43890 ok (by decide) (by decide) (by decide) step43890
theorem fallback : checkGen 3116190 447 = true := check_of_cover (by decide) level3116190
#print axioms fallback
end Q3116190
namespace Q3134670
abbrev gs := gensFor 3134670 447 3134670
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3134670 gs 1 := initial_cover _ _
theorem level2 : Covers 3134670 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3134670 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3134670 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3134670 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2310 : Covers 3134670 gs 2310 :=
  enlarge_seeds (n:=11) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level53130 : Covers 3134670 gs 53130 :=
  enlarge_seeds (n:=23) (ws:=words2310) level2310 ok (by decide) (by decide) (by decide) step2310
theorem level3134670 : Covers 3134670 gs 3134670 :=
  enlarge_seeds (n:=59) (ws:=words53130) level53130 ok (by decide) (by decide) (by decide) step53130
theorem fallback : checkGen 3134670 447 = true := check_of_cover (by decide) level3134670
#print axioms fallback
end Q3134670
namespace Q3131310
abbrev gs := gensFor 3131310 447 3131310
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3131310 gs 1 := initial_cover _ _
theorem level2 : Covers 3131310 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3131310 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3131310 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level210 : Covers 3131310 gs 210 :=
  enlarge_seeds (n:=7) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level2730 : Covers 3131310 gs 2730 :=
  enlarge_seeds (n:=13) (ws:=words210) level210 ok (by decide) (by decide) (by decide) step210
theorem level84630 : Covers 3131310 gs 84630 :=
  enlarge_seeds (n:=31) (ws:=words2730) level2730 ok (by decide) (by decide) (by decide) step2730
theorem level3131310 : Covers 3131310 gs 3131310 :=
  enlarge_seeds (n:=37) (ws:=words84630) level84630 ok (by decide) (by decide) (by decide) step84630
theorem fallback : checkGen 3131310 447 = true := check_of_cover (by decide) level3131310
#print axioms fallback
end Q3131310
namespace Q3120180
abbrev gs := gensFor 3120180 447 3120180
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3120180 gs 1 := initial_cover _ _
theorem level4 : Covers 3120180 gs 4 :=
  enlarge_seeds (n:=4) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level12 : Covers 3120180 gs 12 :=
  enlarge_seeds (n:=3) (ws:=words4) level4 ok (by decide) (by decide) (by decide) step4
theorem level60 : Covers 3120180 gs 60 :=
  enlarge_seeds (n:=5) (ws:=words12) level12 ok (by decide) (by decide) (by decide) step12
theorem level420 : Covers 3120180 gs 420 :=
  enlarge_seeds (n:=7) (ws:=words60) level60 ok (by decide) (by decide) (by decide) step60
theorem level7140 : Covers 3120180 gs 7140 :=
  enlarge_seeds (n:=17) (ws:=words420) level420 ok (by decide) (by decide) (by decide) step420
theorem level135660 : Covers 3120180 gs 135660 :=
  enlarge_seeds (n:=19) (ws:=words7140) level7140 ok (by decide) (by decide) (by decide) step7140
theorem level3120180 : Covers 3120180 gs 3120180 :=
  enlarge_seeds (n:=23) (ws:=words135660) level135660 ok (by decide) (by decide) (by decide) step135660
theorem fallback : checkGen 3120180 447 = true := check_of_cover (by decide) level3120180
#print axioms fallback
end Q3120180
namespace Q3135990
abbrev gs := gensFor 3135990 447 3135990
theorem ok : allowed ⊆ gs := permitted (by decide) (by decide) allowedCheck
theorem level1 : Covers 3135990 gs 1 := initial_cover _ _
theorem level2 : Covers 3135990 gs 2 :=
  enlarge_seeds (n:=2) (ws:=words1) level1 ok (by decide) (by decide) (by decide) step1
theorem level6 : Covers 3135990 gs 6 :=
  enlarge_seeds (n:=3) (ws:=words2) level2 ok (by decide) (by decide) (by decide) step2
theorem level30 : Covers 3135990 gs 30 :=
  enlarge_seeds (n:=5) (ws:=words6) level6 ok (by decide) (by decide) (by decide) step6
theorem level330 : Covers 3135990 gs 330 :=
  enlarge_seeds (n:=11) (ws:=words30) level30 ok (by decide) (by decide) (by decide) step30
theorem level4290 : Covers 3135990 gs 4290 :=
  enlarge_seeds (n:=13) (ws:=words330) level330 ok (by decide) (by decide) (by decide) step330
theorem level72930 : Covers 3135990 gs 72930 :=
  enlarge_seeds (n:=17) (ws:=words4290) level4290 ok (by decide) (by decide) (by decide) step4290
theorem level3135990 : Covers 3135990 gs 3135990 :=
  enlarge_seeds (n:=43) (ws:=words72930) level72930 ok (by decide) (by decide) (by decide) step72930
theorem fallback : checkGen 3135990 447 = true := check_of_cover (by decide) level3135990
#print axioms fallback
end Q3135990
end FM06.Lower.C5
namespace FM06.LowerSum5_423
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 423 = (2254627944158075340875023541183801876094406735476933767322489676646508900227155349030053728376247909804628780964182546180078750822149916533734389792824307192139451265993090139375644195279929/503957066511061891207402648117597233995414270872333140747060546347278974741411932332395730102409640603204780715574809940786042085139907686120083516423829056534532646905854421920000000000000 : Rat) := by
  rw [ces_terms_cap 423 700 (by decide), primes_eq, entries_eq]
  exact s_0_424
end FM06.LowerSum5_423
namespace FM06.Lower.C5.N423
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 423 = base := by
  unfold coreData; simp only [show 423<NP by decide,ite_true,FM06.LowerSum5_423.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2097152≤q) (hi : q<2107412) :
    sumDiv q (wList anchor) 0 ≤ 1082735852821 ∨ Ankeny.Checker.checkGen q 423=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1082735852821) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2102100.fallback
    · exact Q2106720.fallback
    · exact Q2102730.fallback
    · exact Q2102730.fallback
    · exact Q2102730.fallback
    · exact Q2102730.fallback
    · exact Q2102730.fallback
    · exact Q2102730.fallback
    · exact Q2102730.fallback
    · exact Q2102100.fallback
    · exact Q2102730.fallback
    · exact Q2102730.fallback
    · exact Q2102100.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N423
namespace FM06.LowerSum5_424
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 424 = (1535872954816789895256142360729166743115834679099941371571728154685846771965835422256176916839733679735426129169743165628706865604373770474463292105634448907580058245511996598860167900651699/343119704858595330183763505101342797613899078040737457529913563470487812589897485843333263048449117006437297508476466342662837164350575445868993032458777229980958397893347691520000000000000 : Rat) := by
  rw [ces_terms_cap 424 700 (by decide), primes_eq, entries_eq]
  exact s_0_425
end FM06.LowerSum5_424
namespace FM06.Lower.C5.N424
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 424 = base := by
  unfold coreData; simp only [show 424<NP by decide,ite_true,FM06.LowerSum5_424.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2107412≤q) (hi : q<2144762) :
    sumDiv q (wList anchor) 0 ≤ 1084755682764 ∨ Ankeny.Checker.checkGen q 424=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1084755682764) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2132130.fallback
    · exact Q2120580.fallback
    · exact Q2125200.fallback
    · exact Q2132130.fallback
    · exact Q2134860.fallback
    · exact Q2126670.fallback
    · exact Q2134860.fallback
    · exact Q2126670.fallback
    · exact Q2132130.fallback
    · exact Q2134860.fallback
    · exact Q2126670.fallback
    · exact Q2114970.fallback
    · exact Q2114970.fallback
    · exact Q2132130.fallback
    · exact Q2114970.fallback
    · exact Q2134860.fallback
    · exact Q2114970.fallback
    · exact Q2126670.fallback
    · exact Q2132130.fallback
    · exact Q2134860.fallback
    · exact Q2126670.fallback
    · exact Q2114970.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N424
namespace FM06.LowerSum5_425
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 425 = (96042267318692960736059109123146832036329215891087258544698301220500514612001131993026845839372759175280627737979063404894226734666144323621965800771266500337018739351200464072534831104709/21444981553662208136485219068833924850868692377546091095619597716905488286868592865208328940528069812902331094279779146416427322771910965366812064528673576873809899868334230720000000000000 : Rat) := by
  rw [ces_terms_cap 425 700 (by decide), primes_eq, entries_eq]
  exact s_0_426
end FM06.LowerSum5_425
namespace FM06.Lower.C5.N425
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 425 = base := by
  unfold coreData; simp only [show 425<NP by decide,ite_true,FM06.LowerSum5_425.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2144762≤q) (hi : q<2180639) :
    sumDiv q (wList anchor) 0 ≤ 1086980012705 ∨ Ankeny.Checker.checkGen q 425=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1086980012705) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2162160.fallback
    · exact Q2159850.fallback
    · exact Q2150610.fallback
    · exact Q2178330.fallback
    · exact Q2178330.fallback
    · exact Q2178330.fallback
    · exact Q2178330.fallback
    · exact Q2178330.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N425
namespace FM06.LowerSum5_426
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 426 = (384368956978817693909506762397670314913710934378175806726223098011741764911796464828958973401069509727697100040225446056332026159157913216013086289730174922399947276454952906965823071096081/85779926214648832545940876275335699403474769510184364382478390867621953147474371460833315762112279251609324377119116585665709291087643861467248258114694307495239599473336922880000000000000 : Rat) := by
  rw [ces_terms_cap 426 700 (by decide), primes_eq, entries_eq]
  exact s_0_427
end FM06.LowerSum5_426
namespace FM06.Lower.C5.N426
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 426 = base := by
  unfold coreData; simp only [show 426<NP by decide,ite_true,FM06.LowerSum5_426.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2180639≤q) (hi : q<2219281) :
    sumDiv q (wList anchor) 0 ≤ 1088989829040 ∨ Ankeny.Checker.checkGen q 426=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1088989829040) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2192190.fallback
    · exact Q2199120.fallback
    · exact Q2194500.fallback
    · exact Q2192190.fallback
    · exact Q2181270.fallback
    · exact Q2181270.fallback
    · exact Q2192190.fallback
    · exact Q2181270.fallback
    · exact Q2192190.fallback
    · exact Q2181270.fallback
    · exact Q2192190.fallback
    · exact Q2181270.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N426
namespace FM06.LowerSum5_427
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 427 = (12017747138771563375263413060118961786059868931159063803041200778041064758815036859347731806994842775909020936746755873219752696038502393873375853157124998778675587137191092492064698748233/2680622694207776017060652383604240606358586547193261386952449714613186035858574108151041117566008726612791386784972393302053415346488870670851508066084197109226237483541778840000000000000 : Rat) := by
  rw [ces_terms_cap 427 700 (by decide), primes_eq, entries_eq]
  exact s_0_428
end FM06.LowerSum5_427
namespace FM06.Lower.C5.N427
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 427 = base := by
  unfold coreData; simp only [show 427<NP by decide,ite_true,FM06.LowerSum5_427.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2219281≤q) (hi : q<2256405) :
    sumDiv q (wList anchor) 0 ≤ 1091116656181 ∨ Ankeny.Checker.checkGen q 427=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1091116656181) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2222220.fallback
    · exact Q2222220.fallback
    · exact Q2252250.fallback
    · exact Q2238390.fallback
    · exact Q2238390.fallback
    · exact Q2222220.fallback
    · exact Q2227680.fallback
    · exact Q2230410.fallback
    · exact Q2222220.fallback
    · exact Q2230410.fallback
    · exact Q2238390.fallback
    · exact Q2230410.fallback
    · exact Q2222220.fallback
    · exact Q2238390.fallback
    · exact Q2230410.fallback
    · exact Q2222220.fallback
    · exact Q2238390.fallback
    · exact Q2230410.fallback
    · exact Q2238390.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N427
namespace FM06.LowerSum5_428
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 428 = (769531860445667973428732108997773053907491776194448607215602313594879560170430062033263047442520804841321306272333198520336254829621132662383367082489988082622751894931533818951885322919537/171559852429297665091881752550671398806949539020368728764956781735243906294948742921666631524224558503218648754238233171331418582175287722934496516229388614990479198946673845760000000000000 : Rat) := by
  rw [ces_terms_cap 428 700 (by decide), primes_eq, entries_eq]
  exact s_0_429
end FM06.LowerSum5_428
namespace FM06.Lower.C5.N428
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 428 = base := by
  unfold coreData; simp only [show 428<NP by decide,ite_true,FM06.LowerSum5_428.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2256405≤q) (hi : q<2296390) :
    sumDiv q (wList anchor) 0 ≤ 1093116412020 ∨ Ankeny.Checker.checkGen q 428=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1093116412020) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2282280.fallback
    · exact Q2277660.fallback
    · exact Q2282280.fallback
    · exact Q2284590.fallback
    · exact Q2277660.fallback
    · exact Q2284590.fallback
    · exact Q2282280.fallback
    · exact Q2277660.fallback
    · exact Q2284590.fallback
    · exact Q2260830.fallback
    · exact Q2282280.fallback
    · exact Q2260830.fallback
    · exact Q2277660.fallback
    · exact Q2260830.fallback
    · exact Q2284590.fallback
    · exact Q2260830.fallback
    · exact Q2282280.fallback
    · exact Q2277660.fallback
    · exact Q2284590.fallback
    · exact Q2260830.fallback
    · exact Q2282280.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N428
namespace FM06.LowerSum5_429
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 429 = (96240757206626602953320551630292175540608642853069088626761551740941342009612705655075277910618515607263786133363016733700009457114072301640019495202073960402514328897504304603633376756239/21444981553662208136485219068833924850868692377546091095619597716905488286868592865208328940528069812902331094279779146416427322771910965366812064528673576873809899868334230720000000000000 : Rat) := by
  rw [ces_terms_cap 429 700 (by decide), primes_eq, entries_eq]
  exact s_0_430
end FM06.LowerSum5_429
namespace FM06.Lower.C5.N429
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 429 = base := by
  unfold coreData; simp only [show 429<NP by decide,ite_true,FM06.LowerSum5_429.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2296390≤q) (hi : q<2334803) :
    sumDiv q (wList anchor) 0 ≤ 1095321493824 ∨ Ankeny.Checker.checkGen q 429=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1095321493824) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2312310.fallback
    · exact Q2316930.fallback
    · exact Q2326170.fallback
    · exact Q2326170.fallback
    · exact Q2316930.fallback
    · exact Q2323230.fallback
    · exact Q2323230.fallback
    · exact Q2316930.fallback
    · exact Q2326170.fallback
    · exact Q2323230.fallback
    · exact Q2316930.fallback
    · exact Q2326170.fallback
    · exact Q2323230.fallback
    · exact Q2316930.fallback
    · exact Q2326170.fallback
    · exact Q2323230.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N429
namespace FM06.LowerSum5_430
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 430 = (385159210692487337260575492720091425393408423642142116797457559222340604419811098914186189852426263553689661552145509178387148658782729649950014771815489261442233188978805898009223930052631/85779926214648832545940876275335699403474769510184364382478390867621953147474371460833315762112279251609324377119116585665709291087643861467248258114694307495239599473336922880000000000000 : Rat) := by
  rw [ces_terms_cap 430 700 (by decide), primes_eq, entries_eq]
  exact s_0_431
end FM06.LowerSum5_430
namespace FM06.Lower.C5.N430
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 430 = base := by
  unfold coreData; simp only [show 430<NP by decide,ite_true,FM06.LowerSum5_430.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2334803≤q) (hi : q<2373859) :
    sumDiv q (wList anchor) 0 ≤ 1097399448739 ∨ Ankeny.Checker.checkGen q 430=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1097399448739) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2372370.fallback
    · exact Q2342340.fallback
    · exact Q2372370.fallback
    · exact Q2356200.fallback
    · exact Q2370060.fallback
    · exact Q2372370.fallback
    · exact Q2372370.fallback
    · exact Q2363790.fallback
    · exact Q2363790.fallback
    · exact Q2372370.fallback
    · exact Q2363790.fallback
    · exact Q2363790.fallback
    · exact Q2348346.fallback
    · exact Q2348346.fallback
    · exact Q2348346.fallback
    · exact Q2348346.fallback
    · exact Q2348346.fallback
    · exact Q2363790.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N430
namespace FM06.LowerSum5_431
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 431 = (20760972728620982422024607142712156576330851649546958045286334767969697114067767770261368297308151734263556491249275147297966452268174928667842406249320231098700744266706960698512213166444567/4621393524814205853412564709333710805362203207361182631106023307993132725820181762452394886683799044680452350817292406052740088057346813036547999905929155816306033421626026720160000000000000 : Rat) := by
  rw [ces_terms_cap 431 700 (by decide), primes_eq, entries_eq]
  exact s_0_432
end FM06.LowerSum5_431
namespace FM06.Lower.C5.N431
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 431 = base := by
  unfold coreData; simp only [show 431<NP by decide,ite_true,FM06.LowerSum5_431.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2373859≤q) (hi : q<2415927) :
    sumDiv q (wList anchor) 0 ≤ 1099418709295 ∨ Ankeny.Checker.checkGen q 431=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1099418709295) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2402400.fallback
    · exact Q2395470.fallback
    · exact Q2413950.fallback
    · exact Q2395470.fallback
    · exact Q2386020.fallback
    · exact Q2386020.fallback
    · exact Q2381190.fallback
    · exact Q2381190.fallback
    · exact Q2395470.fallback
    · exact Q2386020.fallback
    · exact Q2381190.fallback
    · exact Q2395470.fallback
    · exact Q2386020.fallback
    · exact Q2381190.fallback
    · exact Q2386020.fallback
    · exact Q2381190.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N431
namespace FM06.LowerSum5_432
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 432 = (2658764138351611989996155203091291341243653294969771734875953165004608792857576966130887075288401876412985415942590355024480398330665866306735691126261890855358233525992734198864040527315281201/591538371176218349236808282794714983086362010542231376781570983423120988904983265593906545495526277719097900904613427974750731271340392068678143987958931944487172277968131420180480000000000000 : Rat) := by
  rw [ces_terms_cap 432 700 (by decide), primes_eq, entries_eq]
  exact s_0_433
end FM06.LowerSum5_432
namespace FM06.Lower.C5.N432
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 432 = base := by
  unfold coreData; simp only [show 432<NP by decide,ite_true,FM06.LowerSum5_432.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2415927≤q) (hi : q<2458740) :
    sumDiv q (wList anchor) 0 ≤ 1101494541860 ∨ Ankeny.Checker.checkGen q 432=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1101494541860) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2432430.fallback
    · exact Q2434740.fallback
    · exact Q2434740.fallback
    · exact Q2437890.fallback
    · exact Q2454270.fallback
    · exact Q2454270.fallback
    · exact Q2437890.fallback
    · exact Q2434740.fallback
    · exact Q2437890.fallback
    · exact Q2454270.fallback
    · exact Q2451570.fallback
    · exact Q2451570.fallback
    · exact Q2434740.fallback
    · exact Q2451570.fallback
    · exact Q2437890.fallback
    · exact Q2454270.fallback
    · exact Q2451570.fallback
    · exact Q2434740.fallback
    · exact Q2454270.fallback
    · exact Q2451570.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N432
namespace FM06.LowerSum5_433
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 433 = (35994714751350950034325767769429108275984250720364881171577094315144679582501746449603352088227597073280234839536189231719276591217644813258503352035242974680512222086001023125094038738562158919/8004253584978204538110562076565987114887335955149568317075632369444105881120554812567547943736339945386543471615550447283345832515324680179301135837069297873842049886256278279317120000000000000 : Rat) := by
  rw [ces_terms_cap 433 700 (by decide), primes_eq, entries_eq]
  exact s_0_434
end FM06.LowerSum5_433
namespace FM06.Lower.C5.N433
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 433 = base := by
  unfold coreData; simp only [show 433<NP by decide,ite_true,FM06.LowerSum5_433.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2458740≤q) (hi : q<2499871) :
    sumDiv q (wList anchor) 0 ≤ 1103599955930 ∨ Ankeny.Checker.checkGen q 433=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1103599955930) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2462460.fallback
    · exact Q2492490.fallback
    · exact Q2462460.fallback
    · exact Q2492490.fallback
    · exact Q2474010.fallback
    · exact Q2497110.fallback
    · exact Q2478630.fallback
    · exact Q2478630.fallback
    · exact Q2462460.fallback
    · exact Q2497110.fallback
    · exact Q2492490.fallback
    · exact Q2459730.fallback
    · exact Q2462460.fallback
    · exact Q2459730.fallback
    · exact Q2492490.fallback
    · exact Q2459730.fallback
    · exact Q2497110.fallback
    · exact Q2478630.fallback
    · exact Q2462460.fallback
    · exact Q2492490.fallback
    · exact Q2497110.fallback
    · exact Q2478630.fallback
    · exact Q2459730.fallback
    · exact Q2462460.fallback
    · exact Q2478630.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N433
namespace FM06.LowerSum5_434
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 434 = (144052805711936048725349267082066067438703436301556861217783940744471146260267461728736626853841568791005866060118615567858745284654471403616496468672625024856187465823007701490775671296489948801/32017014339912818152442248306263948459549343820598273268302529477776423524482219250270191774945359781546173886462201789133383330061298720717204543348277191495368199545025113117268480000000000000 : Rat) := by
  rw [ces_terms_cap 434 700 (by decide), primes_eq, entries_eq]
  exact s_0_435
end FM06.LowerSum5_434
namespace FM06.Lower.C5.N434
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 434 = base := by
  unfold coreData; simp only [show 434<NP by decide,ite_true,FM06.LowerSum5_434.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2499871≤q) (hi : q<2541691) :
    sumDiv q (wList anchor) 0 ≤ 1105708217083 ∨ Ankeny.Checker.checkGen q 434=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1105708217083) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2522520.fallback
    · exact Q2513280.fallback
    · exact Q2509710.fallback
    · exact Q2509710.fallback
    · exact Q2509710.fallback
    · exact Q2526810.fallback
    · exact Q2526810.fallback
    · exact Q2526810.fallback
    · exact Q2526810.fallback
    · exact Q2509710.fallback
    · exact Q2509710.fallback
    · exact Q2526810.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N434
namespace FM06.LowerSum5_435
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 435 = (18015801554201334722457164957063830747928120822436603835593371612750106297994003428112179969058702178066587643133988092978047083646873667176836531345631519950725158529142791046359312525909085147/4002126792489102269055281038282993557443667977574784158537816184722052940560277406283773971868169972693271735807775223641672916257662340089650567918534648936921024943128139139658560000000000000 : Rat) := by
  rw [ces_terms_cap 435 700 (by decide), primes_eq, entries_eq]
  exact s_0_436
end FM06.LowerSum5_435
namespace FM06.Lower.C5.N435
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 435 = base := by
  unfold coreData; simp only [show 435<NP by decide,ite_true,FM06.LowerSum5_435.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2541691≤q) (hi : q<2586733) :
    sumDiv q (wList anchor) 0 ≤ 1107777119575 ∨ Ankeny.Checker.checkGen q 435=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1107777119575) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2552550.fallback
    · exact Q2582580.fallback
    · exact Q2552550.fallback
    · exact Q2582580.fallback
    · exact Q2552550.fallback
    · exact Q2545620.fallback
    · exact Q2545620.fallback
    · exact Q2582580.fallback
    · exact Q2552550.fallback
    · exact Q2574390.fallback
    · exact Q2574390.fallback
    · exact Q2582580.fallback
    · exact Q2545410.fallback
    · exact Q2545410.fallback
    · exact Q2545620.fallback
    · exact Q2545410.fallback
    · exact Q2574390.fallback
    · exact Q2552550.fallback
    · exact Q2582580.fallback
    · exact Q2545620.fallback
    · exact Q2574390.fallback
    · exact Q2545410.fallback
    · exact Q2552550.fallback
    · exact Q2582580.fallback
    · exact Q2545620.fallback
    · exact Q2574390.fallback
    · exact Q2545410.fallback
    · exact Q2552550.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N435
namespace FM06.LowerSum5_436
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 436 = (288399363019546075786698560493337563014598300776527912510145119915781019986615529676096681330648285798380294156518706287506936920377064836611113719090257422336980473374534326769101714851608233227/64034028679825636304884496612527896919098687641196546536605058955552847048964438500540383549890719563092347772924403578266766660122597441434409086696554382990736399090050226234536960000000000000 : Rat) := by
  rw [ces_terms_cap 436 700 (by decide), primes_eq, entries_eq]
  exact s_0_437
end FM06.LowerSum5_436
namespace FM06.Lower.C5.N436
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 436 = base := by
  unfold coreData; simp only [show 436<NP by decide,ite_true,FM06.LowerSum5_436.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2586733≤q) (hi : q<2630004) :
    sumDiv q (wList anchor) 0 ≤ 1109875772259 ∨ Ankeny.Checker.checkGen q 436=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1109875772259) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2612610.fallback
    · exact Q2589510.fallback
    · exact Q2612610.fallback
    · exact Q2589510.fallback
    · exact Q2612610.fallback
    · exact Q2589510.fallback
    · exact Q2612610.fallback
    · exact Q2589510.fallback
    · exact Q2624622.fallback
    · exact Q2624622.fallback
    · exact Q2612610.fallback
    · exact Q2624622.fallback
    · exact Q2624622.fallback
    · exact Q2624622.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N436
namespace FM06.LowerSum5_437
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 437 = (36068153814588926892934575700522337798383866519729284042653512054296427229488123002830530187550554364085859985203591177225069019561372944500603233661644477523112090795125888804346647645959710169/8004253584978204538110562076565987114887335955149568317075632369444105881120554812567547943736339945386543471615550447283345832515324680179301135837069297873842049886256278279317120000000000000 : Rat) := by
  rw [ces_terms_cap 437 700 (by decide), primes_eq, entries_eq]
  exact s_0_438
end FM06.LowerSum5_437
namespace FM06.Lower.C5.N437
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 437 = base := by
  unfold coreData; simp only [show 437<NP by decide,ite_true,FM06.LowerSum5_437.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2630004≤q) (hi : q<2676611) :
    sumDiv q (wList anchor) 0 ≤ 1111846345717 ∨ Ankeny.Checker.checkGen q 437=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1111846345717) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2672670.fallback
    · exact Q2642640.fallback
    · exact Q2672670.fallback
    · exact Q2631090.fallback
    · exact Q2649570.fallback
    · exact Q2649570.fallback
    · exact Q2631090.fallback
    · exact Q2672670.fallback
    · exact Q2645370.fallback
    · exact Q2645370.fallback
    · exact Q2672670.fallback
    · exact Q2645370.fallback
    · exact Q2631090.fallback
    · exact Q2661330.fallback
    · exact Q2661330.fallback
    · exact Q2661330.fallback
    · exact Q2649570.fallback
    · exact Q2672670.fallback
    · exact Q2631090.fallback
    · exact Q2649570.fallback
    · exact Q2645370.fallback
    · exact Q2661330.fallback
    · exact Q2649570.fallback
    · exact Q2645370.fallback
    · exact Q2661330.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N437
namespace FM06.LowerSum5_438
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 438 = (144345215976122931269860708816160968506775268912535370059143931507260381820110256960060404122363953773509731466097435581968787771105844017335356424930212272491639557589295945261031292996859707551/32017014339912818152442248306263948459549343820598273268302529477776423524482219250270191774945359781546173886462201789133383330061298720717204543348277191495368199545025113117268480000000000000 : Rat) := by
  rw [ces_terms_cap 438 700 (by decide), primes_eq, entries_eq]
  exact s_0_439
end FM06.LowerSum5_438
namespace FM06.Lower.C5.N438
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 438 = base := by
  unfold coreData; simp only [show 438<NP by decide,ite_true,FM06.LowerSum5_438.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2676611≤q) (hi : q<2721387) :
    sumDiv q (wList anchor) 0 ≤ 1114024096229 ∨ Ankeny.Checker.checkGen q 438=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1114024096229) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2702700.fallback
    · exact Q2709630.fallback
    · exact Q2721180.fallback
    · exact Q2677290.fallback
    · exact Q2709630.fallback
    · exact Q2721180.fallback
    · exact Q2677290.fallback
    · exact Q2691780.fallback
    · exact Q2699970.fallback
    · exact Q2691780.fallback
    · exact Q2699970.fallback
    · exact Q2709630.fallback
    · exact Q2691780.fallback
    · exact Q2721180.fallback
    · exact Q2677290.fallback
    · exact Q2699970.fallback
    · exact Q2698410.fallback
    · exact Q2698410.fallback
    · exact Q2709630.fallback
    · exact Q2698410.fallback
    · exact Q2721180.fallback
    · exact Q2677290.fallback
    · exact Q2691780.fallback
    · exact Q2698410.fallback
    · exact Q2699970.fallback
    · exact Q2709630.fallback
    · exact Q2721180.fallback
    · exact Q2691780.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N438
namespace FM06.LowerSum5_439
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 439 = (1981227385224445111985885706201373810636254277840443614539117029045310614914729565252035851354764202411638797192671131000476170040482482881209930493697231374758634929323224825583296018128485326227/439233415475678974028817093951558542929442560538832561399525326273245310226490445339644193412531654503086573004903330794673602559278441824839149829059177720827082487508313270577526960000000000000 : Rat) := by
  rw [ces_terms_cap 439 700 (by decide), primes_eq, entries_eq]
  exact s_0_440
end FM06.LowerSum5_439
namespace FM06.Lower.C5.N439
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 439 = base := by
  unfold coreData; simp only [show 439<NP by decide,ite_true,FM06.LowerSum5_439.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2721387≤q) (hi : q<2766912) :
    sumDiv q (wList anchor) 0 ≤ 1116108434557 ∨ Ankeny.Checker.checkGen q 439=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1116108434557) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2762760.fallback
    · exact Q2732730.fallback
    · exact Q2762760.fallback
    · exact Q2762760.fallback
    · exact Q2746590.fallback
    · exact Q2746590.fallback
    · exact Q2738190.fallback
    · exact Q2749110.fallback
    · exact Q2762760.fallback
    · exact Q2749110.fallback
    · exact Q2738190.fallback
    · exact Q2738190.fallback
    · exact Q2749110.fallback
    · exact Q2746590.fallback
    · exact Q2762760.fallback
    · exact Q2746590.fallback
    · exact Q2738190.fallback
    · exact Q2749110.fallback
    · exact Q2762760.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N439
namespace FM06.LowerSum5_440
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 440 = (253725205347040902401671608898018092433578413943479790177240025850651529273730834820551022875044878580666225951896204019709463978881332700554745321554705392642228109162165993190820974211970810818231/56221877180886908675688588025799493494968647748970567859139241762975399708990777003474456756804051776395081344627626341718221127587640553579411178119574748265866558401064098633923450880000000000000 : Rat) := by
  rw [ces_terms_cap 440 700 (by decide), primes_eq, entries_eq]
  exact s_0_441
end FM06.LowerSum5_440
namespace FM06.Lower.C5.N440
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 440 = base := by
  unfold coreData; simp only [show 440<NP by decide,ite_true,FM06.LowerSum5_440.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2766912≤q) (hi : q<2815945) :
    sumDiv q (wList anchor) 0 ≤ 1118071881758 ∨ Ankeny.Checker.checkGen q 440=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1118071881758) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2792790.fallback
    · exact Q2788170.fallback
    · exact Q2815890.fallback
    · exact Q2792790.fallback
    · exact Q2815890.fallback
    · exact Q2788170.fallback
    · exact Q2792790.fallback
    · exact Q2781030.fallback
    · exact Q2781030.fallback
    · exact Q2788170.fallback
    · exact Q2781030.fallback
    · exact Q2815890.fallback
    · exact Q2771340.fallback
    · exact Q2771340.fallback
    · exact Q2792790.fallback
    · exact Q2771340.fallback
    · exact Q2788170.fallback
    · exact Q2815890.fallback
    · exact Q2771340.fallback
    · exact Q2781030.fallback
    · exact Q2792790.fallback
    · exact Q2771340.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N440
namespace FM06.LowerSum5_441
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 441 = (15865795277049882990470539431319206940798838419763606543054019083398420023752076376338223011722304859562283382343832673492853083120858999210207974584227029494717052453823047705321129174583115939441/3513867323805431792230536751612468343435540484310660491196202610185962481811923562717153547300253236024692584039226646357388820474227534598713198632473421766616659900066506164620215680000000000000 : Rat) := by
  rw [ces_terms_cap 441 700 (by decide), primes_eq, entries_eq]
  exact s_0_442
end FM06.LowerSum5_441
namespace FM06.Lower.C5.N441
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 441 = base := by
  unfold coreData; simp only [show 441<NP by decide,ite_true,FM06.LowerSum5_441.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2815945≤q) (hi : q<2860260) :
    sumDiv q (wList anchor) 0 ≤ 1120331999536 ∨ Ankeny.Checker.checkGen q 441=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1120331999536) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2852850.fallback
    · exact Q2822820.fallback
    · exact Q2822820.fallback
    · exact Q2852850.fallback
    · exact Q2852850.fallback
    · exact Q2822820.fallback
    · exact Q2831010.fallback
    · exact Q2852850.fallback
    · exact Q2822820.fallback
    · exact Q2831010.fallback
    · exact Q2831010.fallback
    · exact Q2844870.fallback
    · exact Q2844870.fallback
    · exact Q2844870.fallback
    · exact Q2852850.fallback
    · exact Q2822820.fallback
    · exact Q2831010.fallback
    · exact Q2844870.fallback
    · exact Q2852850.fallback
    · exact Q2822820.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N441
namespace FM06.LowerSum5_442
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 442 = (63494916627279384448407660938715321084716462468649834761081847245832483311508899605114566219686323304666178547964839886684942623469330208490026581362297210105693821378392427722585150598670687430639/14055469295221727168922147006449873373742161937242641964784810440743849927247694250868614189201012944098770336156906585429555281896910138394852794529893687066466639600266024658480862720000000000000 : Rat) := by
  rw [ces_terms_cap 442 700 (by decide), primes_eq, entries_eq]
  exact s_0_443
end FM06.LowerSum5_442
namespace FM06.Lower.C5.N442
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 442 = base := by
  unfold coreData; simp only [show 442<NP by decide,ite_true,FM06.LowerSum5_442.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2860260≤q) (hi : q<2910948) :
    sumDiv q (wList anchor) 0 ≤ 1122320665256 ∨ Ankeny.Checker.checkGen q 442=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1122320665256) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2882880.fallback
    · exact Q2905980.fallback
    · exact Q2866710.fallback
    · exact Q2880570.fallback
    · exact Q2905980.fallback
    · exact Q2880570.fallback
    · exact Q2866710.fallback
    · exact Q2877420.fallback
    · exact Q2877420.fallback
    · exact Q2877420.fallback
    · exact Q2905980.fallback
    · exact Q2866710.fallback
    · exact Q2880570.fallback
    · exact Q2861430.fallback
    · exact Q2861430.fallback
    · exact Q2905980.fallback
    · exact Q2861430.fallback
    · exact Q2880570.fallback
    · exact Q2897310.fallback
    · exact Q2897310.fallback
    · exact Q2877420.fallback
    · exact Q2897310.fallback
    · exact Q2861430.fallback
    · exact Q2897310.fallback
    · exact Q2905980.fallback
    · exact Q2877420.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N442
namespace FM06.LowerSum5_443
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 443 = (3517780428724872782150292589122157849415025231227931498356132912775137790684400565382581393190570503632129243743299702973512055065211578712297078844711781713094057196244381244322350158157533896438869/778321612222903141979063890482161738070972217274811298799958878156190689721341069141849510727006091779469407364688702168161623735041398913614973497092862921305590167864731115463377773120000000000000 : Rat) := by
  rw [ces_terms_cap 443 700 (by decide), primes_eq, entries_eq]
  exact s_0_444
end FM06.LowerSum5_443
namespace FM06.Lower.C5.N443
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 443 = base := by
  unfold coreData; simp only [show 443<NP by decide,ite_true,FM06.LowerSum5_443.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2910948≤q) (hi : q<2959646) :
    sumDiv q (wList anchor) 0 ≤ 1124447727755 ∨ Ankeny.Checker.checkGen q 443=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1124447727755) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2912910.fallback
    · exact Q2912910.fallback
    · exact Q2942940.fallback
    · exact Q2940630.fallback
    · exact Q2936010.fallback
    · exact Q2936010.fallback
    · exact Q2940630.fallback
    · exact Q2912910.fallback
    · exact Q2951130.fallback
    · exact Q2929290.fallback
    · exact Q2929290.fallback
    · exact Q2951130.fallback
    · exact Q2912910.fallback
    · exact Q2916690.fallback
    · exact Q2916690.fallback
    · exact Q2916690.fallback
    · exact Q2940630.fallback
    · exact Q2951130.fallback
    · exact Q2929290.fallback
    · exact Q2936010.fallback
    · exact Q2936010.fallback
    · exact Q2951130.fallback
    · exact Q2929290.fallback
    · exact Q2916690.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N443
namespace FM06.LowerSum5_444
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 444 = (56312737298328304831479566728808552582164415112919699520691309300404931281729875986222656935543236443654483968663934837587655342818563482199696775404483176354463612822669169071946415977810328707451279/12453145795566450271665022247714587809135555476396980780799342050499051035541457106269592171632097468471510517835019234690585979760662382617839575953485806740889442685835697847414044369920000000000000 : Rat) := by
  rw [ces_terms_cap 444 700 (by decide), primes_eq, entries_eq]
  exact s_0_445
end FM06.LowerSum5_444
namespace FM06.Lower.C5.N444
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 444 = base := by
  unfold coreData; simp only [show 444<NP by decide,ite_true,FM06.LowerSum5_444.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2959646≤q) (hi : q<3009158) :
    sumDiv q (wList anchor) 0 ≤ 1126523310161 ∨ Ankeny.Checker.checkGen q 444=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1126523310161) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2972970.fallback
    · exact Q3003000.fallback
    · exact Q2984520.fallback
    · exact Q2984520.fallback
    · exact Q3008460.fallback
    · exact Q3008460.fallback
    · exact Q2984520.fallback
    · exact Q3008460.fallback
    · exact Q2990130.fallback
    · exact Q2990130.fallback
    · exact Q2984520.fallback
    · exact Q2990130.fallback
    · exact Q2990130.fallback
    · exact Q3008460.fallback
    · exact Q2960958.fallback
    · exact Q2960958.fallback
    · exact Q2984520.fallback
    · exact Q2960958.fallback
    · exact Q2960958.fallback
    · exact Q3008460.fallback
    · exact Q2960958.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N444
namespace FM06.LowerSum5_445
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 445 = (7042607596099336070357466680753971869749522972283459189333037239609382673540758052902804057254952312421530810258726359859995645539512556820384562277489874106840733365042148279812247041369374054566863/1556643224445806283958127780964323476141944434549622597599917756312381379442682138283699021454012183558938814729377404336323247470082797827229946994185725842611180335729462230926755546240000000000000 : Rat) := by
  rw [ces_terms_cap 445 700 (by decide), primes_eq, entries_eq]
  exact s_0_446
end FM06.LowerSum5_445
namespace FM06.Lower.C5.N445
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 445 = base := by
  unfold coreData; simp only [show 445<NP by decide,ite_true,FM06.LowerSum5_445.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3009158≤q) (hi : q<3062486) :
    sumDiv q (wList anchor) 0 ≤ 1128504965440 ∨ Ankeny.Checker.checkGen q 445=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1128504965440) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3033030.fallback
    · exact Q3028410.fallback
    · exact Q3028410.fallback
    · exact Q3033030.fallback
    · exact Q3060330.fallback
    · exact Q3060330.fallback
    · exact Q3033030.fallback
    · exact Q3038070.fallback
    · exact Q3038070.fallback
    · exact Q3028410.fallback
    · exact Q3060330.fallback
    · exact Q3038070.fallback
    · exact Q3015870.fallback
    · exact Q3058770.fallback
    · exact Q3058770.fallback
    · exact Q3015870.fallback
    · exact Q3028410.fallback
    · exact Q3015870.fallback
    · exact Q3058770.fallback
    · exact Q3015870.fallback
    · exact Q3058770.fallback
    · exact Q3038070.fallback
    · exact Q3028410.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N445
namespace FM06.LowerSum5_446
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 446 = (28184429062521867125300712039660630455308972256190451615318703830312797249464273989669400457706349196702587989860251809769338591961756971372727259121230239169645938863043704803048195336773718971309077/6226572897783225135832511123857293904567777738198490390399671025249525517770728553134796085816048734235755258917509617345292989880331191308919787976742903370444721342917848923707022184960000000000000 : Rat) := by
  rw [ces_terms_cap 446 700 (by decide), primes_eq, entries_eq]
  exact s_0_447
end FM06.LowerSum5_446
namespace FM06.Lower.C5.N446
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 446 = base := by
  unfold coreData; simp only [show 446<NP by decide,ite_true,FM06.LowerSum5_446.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3062486≤q) (hi : q<3110681) :
    sumDiv q (wList anchor) 0 ≤ 1130714671396 ∨ Ankeny.Checker.checkGen q 446=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1130714671396) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3063060.fallback
    · exact Q3093090.fallback
    · exact Q3102330.fallback
    · exact Q3081540.fallback
    · exact Q3081540.fallback
    · exact Q3079230.fallback
    · exact Q3079230.fallback
    · exact Q3102330.fallback
    · exact Q3093090.fallback
    · exact Q3109470.fallback
    · exact Q3109470.fallback
    · exact Q3093090.fallback
    · exact Q3109470.fallback
    · exact Q3102330.fallback
    · exact Q3081540.fallback
    · exact Q3079230.fallback
    · exact Q3063060.fallback
    · exact Q3091110.fallback
    · exact Q3091110.fallback
    · exact Q3091110.fallback
    · exact Q3081540.fallback
    · exact Q3079230.fallback
    · exact Q3091110.fallback
    · exact Q3063060.fallback
    · exact Q3081540.fallback
    · exact Q3063060.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N446
namespace FM06.LowerSum5_447
open LLS.Check W03Uniform W03Analytic
open W03Uniform.Tables
theorem cesaro : cesLo 447 = (881198909585618517235175087222819661491991915677945014251361684153685261998013357425763002402142643131178946077657417069592965252345838040001971076776104406400144859903520745683248777038917191364561/194580403055725785494765972620540434517743054318702824699989719539047672430335267285462377681751522944867351841172175542040405933760349728403743374273215730326397541966182778865844443280000000000000 : Rat) := by
  rw [ces_terms_cap 447 700 (by decide), primes_eq, entries_eq]
  exact s_0_448
end FM06.LowerSum5_447
namespace FM06.Lower.C5.N447
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 447 = base := by
  unfold coreData; simp only [show 447<NP by decide,ite_true,FM06.LowerSum5_447.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 3110681≤q) (hi : q<3145728) :
    sumDiv q (wList anchor) 0 ≤ 1133491332311 ∨ Ankeny.Checker.checkGen q 447=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1133491332311) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3116190.fallback
    · exact Q3134670.fallback
    · exact Q3134670.fallback
    · exact Q3116190.fallback
    · exact Q3131310.fallback
    · exact Q3131310.fallback
    · exact Q3120180.fallback
    · exact Q3120180.fallback
    · exact Q3120180.fallback
    · exact Q3116190.fallback
    · exact Q3134670.fallback
    · exact Q3131310.fallback
    · exact Q3135990.fallback
    · exact Q3135990.fallback
    · exact Q3135990.fallback
    · exact Q3135990.fallback
    · exact Q3131310.fallback
    · exact Q3120180.fallback
    · exact Q3120180.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C5.N447
namespace FM06.Lower.C5
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem push {p : Nat × Nat} {xs : BlockList} (h : blockOK 1024 p.1 p.2 = true) (ht : accepted 1024 xs) : accepted 1024 (p::xs) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact h; exact ht z hm
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) : accepted 1024 (xs++ys) := by
  intro z hz; exact (List.mem_append.mp hz).elim (a z) (b z)
def part0 : BlockList := N423.blocks
theorem partOK0 : accepted 1024 part0 := N423.all_blocks
def part1 : BlockList := N424.blocks
theorem partOK1 : accepted 1024 part1 := N424.all_blocks
def part2 : BlockList := N425.blocks
theorem partOK2 : accepted 1024 part2 := N425.all_blocks
def part3 : BlockList := N426.blocks
theorem partOK3 : accepted 1024 part3 := N426.all_blocks
def part4 : BlockList := N427.blocks
theorem partOK4 : accepted 1024 part4 := N427.all_blocks
def part5 : BlockList := N428.blocks
theorem partOK5 : accepted 1024 part5 := N428.all_blocks
def part6 : BlockList := N429.blocks
theorem partOK6 : accepted 1024 part6 := N429.all_blocks
def part7 : BlockList := N430.blocks
theorem partOK7 : accepted 1024 part7 := N430.all_blocks
def part8 : BlockList := N431.blocks
theorem partOK8 : accepted 1024 part8 := N431.all_blocks
def part9 : BlockList := N432.blocks
theorem partOK9 : accepted 1024 part9 := N432.all_blocks
def part10 : BlockList := N433.blocks
theorem partOK10 : accepted 1024 part10 := N433.all_blocks
def part11 : BlockList := N434.blocks
theorem partOK11 : accepted 1024 part11 := N434.all_blocks
def part12 : BlockList := N435.blocks
theorem partOK12 : accepted 1024 part12 := N435.all_blocks
def part13 : BlockList := N436.blocks
theorem partOK13 : accepted 1024 part13 := N436.all_blocks
def part14 : BlockList := N437.blocks
theorem partOK14 : accepted 1024 part14 := N437.all_blocks
def part15 : BlockList := N438.blocks
theorem partOK15 : accepted 1024 part15 := N438.all_blocks
def part16 : BlockList := N439.blocks
theorem partOK16 : accepted 1024 part16 := N439.all_blocks
def part17 : BlockList := N440.blocks
theorem partOK17 : accepted 1024 part17 := N440.all_blocks
def part18 : BlockList := N441.blocks
theorem partOK18 : accepted 1024 part18 := N441.all_blocks
def part19 : BlockList := N442.blocks
theorem partOK19 : accepted 1024 part19 := N442.all_blocks
def part20 : BlockList := N443.blocks
theorem partOK20 : accepted 1024 part20 := N443.all_blocks
def part21 : BlockList := N444.blocks
theorem partOK21 : accepted 1024 part21 := N444.all_blocks
def part22 : BlockList := N445.blocks
theorem partOK22 : accepted 1024 part22 := N445.all_blocks
def part23 : BlockList := N446.blocks
theorem partOK23 : accepted 1024 part23 := N446.all_blocks
def part24 : BlockList := N447.blocks
theorem partOK24 : accepted 1024 part24 := N447.all_blocks
def schedule : BlockList := ((((part0 ++ (part1 ++ part2)) ++ (part3 ++ (part4 ++ part5))) ++ ((part6 ++ (part7 ++ part8)) ++ (part9 ++ (part10 ++ part11)))) ++ (((part12 ++ (part13 ++ part14)) ++ (part15 ++ (part16 ++ part17))) ++ ((part18 ++ (part19 ++ part20)) ++ ((part21 ++ part22) ++ (part23 ++ part24)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join partOK0 (join partOK1 partOK2)) (join partOK3 (join partOK4 partOK5))) (join (join partOK6 (join partOK7 partOK8)) (join partOK9 (join partOK10 partOK11)))) (join (join (join partOK12 (join partOK13 partOK14)) (join partOK15 (join partOK16 partOK17))) (join (join partOK18 (join partOK19 partOK20)) (join (join partOK21 partOK22) (join partOK23 partOK24)))))
theorem row_count : schedule.length = 416 := by decide +kernel
theorem closed : checkChunk 1024 10 2097152 3145728 = true :=
  chunk_of_linked _ _ _ _ schedule (by decide) (by decide) (by decide +kernel) all_blocks (by rw [row_count]; decide)
theorem sound : ∀ q : Nat, 2097152 ≤ q → q < 3145728 → LLS.Good2 q := checkChunk_sound closed
#check closed
#check sound
#print axioms all_blocks
#print axioms row_count
#print axioms closed
#print axioms sound
end FM06.Lower.C5
set_option exponentiation.threshold 4096

namespace FM06.LowerExtended
theorem contiguous_good (q : Nat) (lo : 2097152 ≤ q) (hi : q < 2^2500) : LLS.Good2 q := by
  rcases lt_or_ge q 3145728 with h | h
  · exact FM06.Lower.C5.sound q lo h
  rcases lt_or_ge q 4194304 with h | h
  · exact FM06.Lower.C6.sound q (by omega) h
  rcases lt_or_ge q 6291456 with h | h
  · exact FM06.Lower.C7.sound q (by omega) h
  exact FM06.LowerCampaign.contiguous_good q h hi
#check contiguous_good
#print axioms contiguous_good
end FM06.LowerExtended
