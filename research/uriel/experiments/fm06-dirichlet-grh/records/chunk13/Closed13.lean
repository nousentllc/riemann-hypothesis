import Route13
import Fallback13
import SplitData
import Cert13_0
import Cert13_1
import Cert13_2
import Cert13_3
import Cert13_4
import Cert13_5
import Cert13_6
namespace FM06.C13
open LLS.Check FM06.Dyadic W03Uniform
set_option exponentiation.threshold 4096
set_option maxRecDepth 60000
theorem split_left : UniformBlock 134217728 139686483 := valid_sound (a := 134217728) (r := split0) splitCheck0
theorem split_right : UniformBlock 139686483 142606336 := valid_sound (a := 139686483) (r := split1) splitCheck1
theorem after_split_fails : unifOK (mkBD 1024 134217728 139686484) = false := by
  have ha : logLo 134217728 1024 = (187149738681/10000000000 : Rat) := lo_bits (certified_bits 134217728 1024 27648 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 139686484 1024 = (750223518969/40000000000 : Rat) := hi_bits (certified_bits 139686484 1024 27707 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x := 700) ha hb (by decide +kernel)
  rw [Families.N700.core_eq] at hd
  rw [hd, test_eq]
  change (_ && decide (0 < FM06.Dyadic.margin _)) = false
  rw [margin_tab]
  have hn : ¬ 0 < marginTab (endpoints Families.N700.base (187149738681/10000000000 : Rat) (750223518969/40000000000 : Rat)) := by decide +kernel
  simp only [hn,decide_false,Bool.and_false]
theorem unsplit_uniform_fails : unifOK (mkBD 1024 134217728 142606336) = false := by
  have ha : logLo 134217728 1024 = (187149738681/10000000000 : Rat) := lo_bits (certified_bits 134217728 1024 27648 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 142606336 1024 = (1502071601643/80000000000 : Rat) := hi_bits (certified_bits 142606336 1024 27737 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x := 700) ha hb (by decide +kernel)
  rw [Families.N700.core_eq] at hd
  rw [hd, test_eq]
  change (_ && decide (0 < FM06.Dyadic.margin _)) = false
  rw [margin_tab]
  have hn : ¬ 0 < marginTab (endpoints Families.N700.base (187149738681/10000000000 : Rat) (1502071601643/80000000000 : Rat)) := by decide +kernel
  simp only [hn,decide_false,Bool.and_false]
private theorem section2 : Route UniformBlock 142606336 261473816 10 := fromWalk rows2 check2
private theorem section12 : Route UniformBlock 261473816 479421587 10 := fromWalk rows12 check12
private theorem section22 : Route UniformBlock 479421587 879036623 10 := fromWalk rows22 check22
private theorem section32 : Route UniformBlock 879036623 1611745084 10 := fromWalk rows32 check32
private theorem section42 : Route UniformBlock 1611745084 2955192256 10 := fromWalk rows42 check42
private theorem section52 : Route UniformBlock 2955192256 5418450706 10 := fromWalk rows52 check52
private theorem section62 : Route UniformBlock 5418450706 9934923190 10 := fromWalk rows62 check62
private theorem section72 : Route UniformBlock 9934923190 18216037049 10 := fromWalk rows72 check72
private theorem section82 : Route UniformBlock 18216037049 33399755535 10 := fromWalk rows82 check82
private theorem section92 : Route UniformBlock 33399755535 61239646518 10 := fromWalk rows92 check92
private theorem section102 : Route UniformBlock 61239646518 112285082505 10 := fromWalk rows102 check102
private theorem section112 : Route UniformBlock 112285082505 205878715346 10 := fromWalk rows112 check112
private theorem section122 : Route UniformBlock 205878715346 377485989121 10 := fromWalk rows122 check122
private theorem section132 : Route UniformBlock 377485989121 692134064200 10 := fromWalk rows132 check132
private theorem section142 : Route UniformBlock 692134064200 1269052565217 10 := fromWalk rows142 check142
private theorem section152 : Route UniformBlock 1269052565217 2326853273936 10 := fromWalk rows152 check152
private theorem section162 : Route UniformBlock 2326853273936 4266368712243 10 := fromWalk rows162 check162
private theorem section172 : Route UniformBlock 4266368712243 7822539647298 10 := fromWalk rows172 check172
private theorem section182 : Route UniformBlock 7822539647298 14342906265455 10 := fromWalk rows182 check182
private theorem section192 : Route UniformBlock 14342906265455 26298231701604 10 := fromWalk rows192 check192
private theorem section202 : Route UniformBlock 26298231701604 48218748545899 10 := fromWalk rows202 check202
private theorem section212 : Route UniformBlock 48218748545899 88410800304529 10 := fromWalk rows212 check212
private theorem section222 : Route UniformBlock 88410800304529 162104364924506 10 := fromWalk rows222 check222
private theorem section232 : Route UniformBlock 162104364924506 297224151767254 10 := fromWalk rows232 check232
private theorem section242 : Route UniformBlock 297224151767254 544971114349123 10 := fromWalk rows242 check242
private theorem section252 : Route UniformBlock 544971114349123 999224032465208 10 := fromWalk rows252 check252
private theorem section262 : Route UniformBlock 999224032465208 1832113007032518 10 := fromWalk rows262 check262
private theorem section272 : Route UniformBlock 1832113007032518 3359244735393828 10 := fromWalk rows272 check272
private theorem section282 : Route UniformBlock 3359244735393828 6159295386777892 10 := fromWalk rows282 check282
private theorem section292 : Route UniformBlock 6159295386777892 11293288417444171 10 := fromWalk rows292 check292
private theorem section302 : Route UniformBlock 11293288417444171 20706648288595517 10 := fromWalk rows302 check302
private theorem section312 : Route UniformBlock 20706648288595517 37966380340141114 10 := fromWalk rows312 check312
private theorem section322 : Route UniformBlock 37966380340141114 69612716459097379 10 := fromWalk rows322 check322
private theorem section332 : Route UniformBlock 69612716459097379 127637405762676299 10 := fromWalk rows332 check332
private theorem section342 : Route UniformBlock 127637405762676299 234027749217320392 10 := fromWalk rows342 check342
private theorem section352 : Route UniformBlock 234027749217320392 429098249658569455 10 := fromWalk rows352 check352
private theorem section362 : Route UniformBlock 429098249658569455 786766990136146168 10 := fromWalk rows362 check362
private theorem section372 : Route UniformBlock 786766990136146168 1442565420065047161 10 := fromWalk rows372 check372
private theorem section382 : Route UniformBlock 1442565420065047161 2644995300079048818 10 := fromWalk rows382 check382
private theorem section392 : Route UniformBlock 2644995300079048818 4849693497522489287 10 := fromWalk rows392 check392
private theorem section402 : Route UniformBlock 4849693497522489287 8892086507378295109 10 := fromWalk rows402 check402
private theorem section412 : Route UniformBlock 8892086507378295109 16303958692460123319 10 := fromWalk rows412 check412
private theorem section422 : Route UniformBlock 16303958692460123319 29893891475851034603 10 := fromWalk rows422 check422
private theorem section432 : Route UniformBlock 29893891475851034603 54811519363283914877 10 := fromWalk rows432 check432
private theorem section442 : Route UniformBlock 54811519363283914877 100498881429960082228 10 := fromWalk rows442 check442
private theorem section452 : Route UniformBlock 100498881429960082228 184268294073942161749 10 := fromWalk rows452 check452
private theorem section462 : Route UniformBlock 184268294073942161749 337862508694533981788 10 := fromWalk rows462 check462
private theorem section472 : Route UniformBlock 337862508694533981788 619482995460728249803 10 := fromWalk rows472 check472
private theorem section482 : Route UniformBlock 619482995460728249803 1135844231867580407301 10 := fromWalk rows482 check482
private theorem section492 : Route UniformBlock 1135844231867580407301 2082611029714118348220 10 := fromWalk rows492 check492
private theorem section502 : Route UniformBlock 2082611029714118348220 3818541820611675290117 10 := fromWalk rows502 check502
private theorem section512 : Route UniformBlock 3818541820611675290117 7001433022162524986110 10 := fromWalk rows512 check512
private theorem section522 : Route UniformBlock 7001433022162524986110 12837377896250344390446 10 := fromWalk rows522 check522
private theorem section532 : Route UniformBlock 12837377896250344390446 23537791582020426939787 10 := fromWalk rows532 check532
private theorem section542 : Route UniformBlock 23537791582020426939787 43157382842212426845734 10 := fromWalk rows542 check542
private theorem section552 : Route UniformBlock 43157382842212426845734 79130605235370767260377 10 := fromWalk rows552 check552
private theorem section562 : Route UniformBlock 79130605235370767260377 145088795300894319358042 10 := fromWalk rows562 check562
private theorem section572 : Route UniformBlock 145088795300894319358042 266025496193921282120354 10 := fromWalk rows572 check572
private theorem section582 : Route UniformBlock 266025496193921282120354 487767263340050676220814 10 := fromWalk rows582 check582
private theorem section592 : Route UniformBlock 487767263340050676220814 894338725385972147879977 10 := fromWalk rows592 check592
private theorem section602 : Route UniformBlock 894338725385972147879977 1639802044622641081690949 10 := fromWalk rows602 check602
private theorem section612 : Route UniformBlock 1639802044622641081690949 3006635706608943419827405 10 := fromWalk rows612 check612
private theorem section622 : Route UniformBlock 3006635706608943419827405 5512774119229833606445569 10 := fromWalk rows622 check622
private theorem section632 : Route UniformBlock 5512774119229833606445569 10107868546511283810235417 10 := fromWalk rows632 check632
private theorem section642 : Route UniformBlock 10107868546511283810235417 18533138551271847445593190 10 := fromWalk rows642 check642
private theorem section652 : Route UniformBlock 18533138551271847445593190 33981172487565582652284779 10 := fromWalk rows652 check652
private theorem section662 : Route UniformBlock 33981172487565582652284779 62305695305474352538902964 10 := fromWalk rows662 check662
private theorem section672 : Route UniformBlock 62305695305474352538902964 114239721096119127211782930 10 := fromWalk rows672 check672
private theorem section682 : Route UniformBlock 114239721096119127211782930 209462615129060494750261458 10 := fromWalk rows682 check682
private theorem section692 : Route UniformBlock 209462615129060494750261458 384057197581826025580501006 10 := fromWalk rows692 check692
private theorem section702 : Route UniformBlock 384057197581826025580501006 704182609978031632768555814 10 := fromWalk rows702 check702
private theorem section712 : Route UniformBlock 704182609978031632768555814 1291144004897404463507505014 10 := fromWalk rows712 check712
private theorem section722 : Route UniformBlock 1291144004897404463507505014 2367358718833621589931533263 10 := fromWalk rows722 check722
private theorem section732 : Route UniformBlock 2367358718833621589931533263 4340636894397303244628863978 10 := fromWalk rows732 check732
private theorem section742 : Route UniformBlock 4340636894397303244628863978 7958713015949664152873435064 10 := fromWalk rows742 check742
private theorem section752 : Route UniformBlock 7958713015949664152873435064 14592585007975310676013497651 10 := fromWalk rows752 check752
private theorem section762 : Route UniformBlock 14592585007975310676013497651 26756026607346710390655973305 10 := fromWalk rows762 check762
private theorem section772 : Route UniformBlock 26756026607346710390655973305 49058131881485787088720582815 10 := fromWalk rows772 check772
private theorem section782 : Route UniformBlock 49058131881485787088720582815 89949839676135498777827317239 10 := fromWalk rows782 check782
private theorem section792 : Route UniformBlock 89949839676135498777827317239 164926248665737711348030794171 10 := fromWalk rows792 check792
private theorem section802 : Route UniformBlock 164926248665737711348030794171 302398176549161008304970064682 10 := fromWalk rows802 check802
private theorem section812 : Route UniformBlock 302398176549161008304970064682 554457873868167029405633259379 10 := fromWalk rows812 check812
private theorem section822 : Route UniformBlock 554457873868167029405633259379 1016618345396769401149580765143 10 := fromWalk rows822 check822
private theorem section832 : Route UniformBlock 1016618345396769401149580765143 1267650600228229401496703205376 4 := fromWalk rows832 check832
theorem suffix : Route UniformBlock 142606336 hi 834 := (join (join (join (join (join (join section2 section12) (join section22 (join section32 section42))) (join (join section52 section62) (join section72 (join section82 section92)))) (join (join (join section102 section112) (join section122 (join section132 section142))) (join (join section152 (join section162 section172)) (join section182 (join section192 section202))))) (join (join (join (join section212 section222) (join section232 (join section242 section252))) (join (join section262 section272) (join section282 (join section292 section302)))) (join (join (join section312 section322) (join section332 (join section342 section352))) (join (join section362 (join section372 section382)) (join section392 (join section402 section412)))))) (join (join (join (join (join section422 section432) (join section442 (join section452 section462))) (join (join section472 section482) (join section492 (join section502 section512)))) (join (join (join section522 section532) (join section542 (join section552 section562))) (join (join section572 (join section582 section592)) (join section602 (join section612 section622))))) (join (join (join (join section632 section642) (join section652 (join section662 section672))) (join (join section682 section692) (join section702 (join section712 section722)))) (join (join (join section732 section742) (join section752 (join section762 section772))) (join (join section782 (join section792 section802)) (join section812 (join section822 section832)))))))
theorem suffix_ok : checkChunk 1024 4 142606336 hi = true := chunk_route (project suffix) (by decide) (by decide +kernel)
theorem split_range (q : Nat) (lo : 2^27 ≤ q) (up : q < 2^100) : LLS.Good2 q := by
  by_cases h : q < 139686483
  · exact blockOK_sound 1024 _ _ (by decide) (by decide) split_left.2 q lo h
  by_cases k : q < 142606336
  · exact blockOK_sound 1024 _ _ (by decide) (by decide) split_right.2 q (by omega) k
  exact checkChunk_sound suffix_ok q (by omega) up
theorem chunk13 : checkChunk 1024 4 (2^27) (2^100) = true := by
  have h : Route edge (2^27) hi 835 := .step (by decide +kernel) (by decide +kernel) original_first (project suffix)
  exact chunk_route h (by decide) (by decide +kernel)
theorem chunk13_sound : ∀ q : Nat, 2^27 ≤ q → q < 2^100 → LLS.Good2 q := checkChunk_sound chunk13
#check split_left
#print axioms split_left
#check split_right
#print axioms split_right
#check after_split_fails
#print axioms after_split_fails
#check unsplit_uniform_fails
#print axioms unsplit_uniform_fails
#check suffix
#print axioms suffix
#check split_range
#print axioms split_range
#check original_first
#print axioms original_first
#check chunk13
#print axioms chunk13
#check chunk13_sound
#print axioms chunk13_sound
end FM06.C13
