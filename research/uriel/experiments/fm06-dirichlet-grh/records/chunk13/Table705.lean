import FastLogs
namespace FM06.C13.Table705
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
def primes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701]
def entries : List (Nat × Rat) := [(2,(6931471803/10000000000 : Rat)), (3,(11249778736269/10240000000000 : Rat)), (5,(16476108475731/10240000000000 : Rat)), (7,(9960524980911/5120000000000 : Rat)), (11,(12275636563113/5120000000000 : Rat)), (13,(26263346661567/10240000000000 : Rat)), (17,(5801641899111/2048000000000 : Rat)), (19,(30144970871247/10240000000000 : Rat)), (23,(4013322173937/1280000000000 : Rat)), (29,(17238570374061/5120000000000 : Rat)), (31,(35163356456619/10240000000000 : Rat)), (37,(18486235298601/5120000000000 : Rat)), (41,(19013027155629/5120000000000 : Rat)), (43,(9627814334367/2560000000000 : Rat)), (47,(39419280143661/10240000000000 : Rat)), (53,(8130616424919/2048000000000 : Rat)), (59,(41748254669469/10240000000000 : Rat)), (61,(42094828259619/10240000000000 : Rat)), (67,(43051371368433/10240000000000 : Rat)), (71,(43647477943491/10240000000000 : Rat)), (73,(21965834143707/5120000000000 : Rat)), (79,(8948530097673/2048000000000 : Rat)), (83,(353505061953/80000000000 : Rat)), (89,(45962589525693/10240000000000 : Rat)), (97,(23421443222337/5120000000000 : Rat)), (101,(23629387376427/5120000000000 : Rat)), (103,(23726427981669/5120000000000 : Rat)), (107,(47847949856109/10240000000000 : Rat)), (109,(4803509959479/1024000000000 : Rat)), (113,(48402467600349/10240000000000 : Rat)), (127,(12400403055567/2560000000000 : Rat)), (131,(24960229962603/5120000000000 : Rat)), (137,(12594484266051/2560000000000 : Rat)), (139,(50523497972067/10240000000000 : Rat)), (149,(1601169986493/320000000000 : Rat)), (151,(12844017250959/2560000000000 : Rat)), (157,(51771162896607/10240000000000 : Rat)), (163,(2086373012703/409600000000 : Rat)), (167,(1310048170767/256000000000 : Rat)), (173,(52769294836239/10240000000000 : Rat)), (179,(53115868426389/10240000000000 : Rat)), (181,(53226771975237/10240000000000 : Rat)), (191,(53781289719477/10240000000000 : Rat)), (193,(26942630898261/5120000000000 : Rat)), (197,(13523301487653/2560000000000 : Rat)), (199,(54197178027657/10240000000000 : Rat)), (211,(27400108037259/5120000000000 : Rat)), (223,(13842149190591/2560000000000 : Rat)), (227,(27774407514621/5120000000000 : Rat)), (229,(55638924162681/10240000000000 : Rat)), (233,(13953052739439/2560000000000 : Rat)), (239,(5607560688627/1024000000000 : Rat)), (241,(28079392273953/5120000000000 : Rat)), (251,(28287336428043/5120000000000 : Rat)), (257,(56817274369191/10240000000000 : Rat)), (263,(57052944410493/10240000000000 : Rat)), (269,(11457722890359/2048000000000 : Rat)), (271,(14341215160407/2560000000000 : Rat)), (277,(14396666934831/2560000000000 : Rat)), (281,(57732228647187/10240000000000 : Rat)), (283,(2890423741851/512000000000 : Rat)), (293,(58161979898973/10240000000000 : Rat)), (307,(2932012572669/512000000000 : Rat)), (311,(58771949417637/10240000000000 : Rat)), (313,(7354291582983/1280000000000 : Rat)), (317,(58966030628121/10240000000000 : Rat)), (331,(59409644823513/10240000000000 : Rat)), (337,(29798397281097/5120000000000 : Rat)), (347,(59894847849723/10240000000000 : Rat)), (349,(59950299624147/10240000000000 : Rat)), (353,(30034067322399/5120000000000 : Rat)), (359,(60241421439873/10240000000000 : Rat)), (367,(15117540002343/2560000000000 : Rat)), (373,(15159128833161/2560000000000 : Rat)), (379,(60795939184113/10240000000000 : Rat)), (383,(60906842732961/10240000000000 : Rat)), (389,(6106626658443/1024000000000 : Rat)), (397,(1531855268463/256000000000 : Rat)), (401,(30685625671881/5120000000000 : Rat)), (409,(15394798874463/2560000000000 : Rat)), (419,(61821797010957/10240000000000 : Rat)), (421,(30935158656789/5120000000000 : Rat)), (431,(62112918826683/10240000000000 : Rat)), (433,(7770179891163/1280000000000 : Rat)), (439,(15575017141341/2560000000000 : Rat)), (443,(31198554585303/5120000000000 : Rat)), (449,(31267869303333/5120000000000 : Rat)), (457,(7839494609193/1280000000000 : Rat)), (461,(3139956726759/512000000000 : Rat)), (463,(62847654837801/10240000000000 : Rat)), (467,(1573444099281/256000000000 : Rat)), (479,(63194228427951/10240000000000 : Rat)), (487,(31683757611513/5120000000000 : Rat)), (491,(31725346442331/5120000000000 : Rat)), (499,(31808524103967/5120000000000 : Rat)), (503,(63693294397767/10240000000000 : Rat)), (509,(63818060890221/10240000000000 : Rat)), (521,(64053730931523/10240000000000 : Rat)), (523,(64095319762341/10240000000000 : Rat)), (541,(64441893352491/10240000000000 : Rat)), (547,(64552796901339/10240000000000 : Rat)), (557,(3236997332001/512000000000 : Rat)), (563,(16212712547217/2560000000000 : Rat)), (569,(64954822265913/10240000000000 : Rat)), (571,(64996411096731/10240000000000 : Rat)), (577,(4068773948361/640000000000 : Rat)), (587,(65273669968851/10240000000000 : Rat)), (593,(8172205255737/1280000000000 : Rat)), (599,(65481614122941/10240000000000 : Rat)), (601,(16379067870489/2560000000000 : Rat)), (607,(65620243559001/10240000000000 : Rat)), (613,(65717284164243/10240000000000 : Rat)), (617,(65786598882273/10240000000000 : Rat)), (619,(8227657030161/1280000000000 : Rat)), (631,(16503834362943/2560000000000 : Rat)), (641,(66174761303241/10240000000000 : Rat)), (643,(4138088666391/640000000000 : Rat)), (647,(66271801908483/10240000000000 : Rat)), (653,(2654753700549/409600000000 : Rat)), (659,(16614737911791/2560000000000 : Rat)), (661,(66493609006179/10240000000000 : Rat)), (673,(66673827273057/10240000000000 : Rat)), (677,(16684052629821/2560000000000 : Rat)), (683,(66826319652723/10240000000000 : Rat)), (691,(33472077336687/5120000000000 : Rat)), (701,(838708088163/128000000000 : Rat))]
theorem primes_eq : primesL.filter (· ≤ 705) = primes := by
  rw [primes_bounded 705 (by decide)]
  decide +kernel
theorem l2 : logLo 2 MP = (6931471803/10000000000 : Rat) :=
  certified_log 2 1024 (6931471803/10000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l3 : logLo 3 MP = (11249778736269/10240000000000 : Rat) :=
  certified_log 3 1623 (11249778736269/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l5 : logLo 5 MP = (16476108475731/10240000000000 : Rat) :=
  certified_log 5 2377 (16476108475731/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l7 : logLo 7 MP = (9960524980911/5120000000000 : Rat) :=
  certified_log 7 2874 (9960524980911/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l11 : logLo 11 MP = (12275636563113/5120000000000 : Rat) :=
  certified_log 11 3542 (12275636563113/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l13 : logLo 13 MP = (26263346661567/10240000000000 : Rat) :=
  certified_log 13 3789 (26263346661567/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l17 : logLo 17 MP = (5801641899111/2048000000000 : Rat) :=
  certified_log 17 4185 (5801641899111/2048000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l19 : logLo 19 MP = (30144970871247/10240000000000 : Rat) :=
  certified_log 19 4349 (30144970871247/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l23 : logLo 23 MP = (4013322173937/1280000000000 : Rat) :=
  certified_log 23 4632 (4013322173937/1280000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l29 : logLo 29 MP = (17238570374061/5120000000000 : Rat) :=
  certified_log 29 4974 (17238570374061/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l31 : logLo 31 MP = (35163356456619/10240000000000 : Rat) :=
  certified_log 31 5073 (35163356456619/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l37 : logLo 37 MP = (18486235298601/5120000000000 : Rat) :=
  certified_log 37 5334 (18486235298601/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l41 : logLo 41 MP = (19013027155629/5120000000000 : Rat) :=
  certified_log 41 5486 (19013027155629/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l43 : logLo 43 MP = (9627814334367/2560000000000 : Rat) :=
  certified_log 43 5556 (9627814334367/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l47 : logLo 47 MP = (39419280143661/10240000000000 : Rat) :=
  certified_log 47 5687 (39419280143661/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l53 : logLo 53 MP = (8130616424919/2048000000000 : Rat) :=
  certified_log 53 5865 (8130616424919/2048000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l59 : logLo 59 MP = (41748254669469/10240000000000 : Rat) :=
  certified_log 59 6023 (41748254669469/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l61 : logLo 61 MP = (42094828259619/10240000000000 : Rat) :=
  certified_log 61 6073 (42094828259619/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l67 : logLo 67 MP = (43051371368433/10240000000000 : Rat) :=
  certified_log 67 6211 (43051371368433/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l71 : logLo 71 MP = (43647477943491/10240000000000 : Rat) :=
  certified_log 71 6297 (43647477943491/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l73 : logLo 73 MP = (21965834143707/5120000000000 : Rat) :=
  certified_log 73 6338 (21965834143707/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l79 : logLo 79 MP = (8948530097673/2048000000000 : Rat) :=
  certified_log 79 6455 (8948530097673/2048000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l83 : logLo 83 MP = (353505061953/80000000000 : Rat) :=
  certified_log 83 6528 (353505061953/80000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l89 : logLo 89 MP = (45962589525693/10240000000000 : Rat) :=
  certified_log 89 6631 (45962589525693/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l97 : logLo 97 MP = (23421443222337/5120000000000 : Rat) :=
  certified_log 97 6758 (23421443222337/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l101 : logLo 101 MP = (23629387376427/5120000000000 : Rat) :=
  certified_log 101 6818 (23629387376427/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l103 : logLo 103 MP = (23726427981669/5120000000000 : Rat) :=
  certified_log 103 6846 (23726427981669/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l107 : logLo 107 MP = (47847949856109/10240000000000 : Rat) :=
  certified_log 107 6903 (47847949856109/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l109 : logLo 109 MP = (4803509959479/1024000000000 : Rat) :=
  certified_log 109 6930 (4803509959479/1024000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l113 : logLo 113 MP = (48402467600349/10240000000000 : Rat) :=
  certified_log 113 6983 (48402467600349/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l127 : logLo 127 MP = (12400403055567/2560000000000 : Rat) :=
  certified_log 127 7156 (12400403055567/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l131 : logLo 131 MP = (24960229962603/5120000000000 : Rat) :=
  certified_log 131 7202 (24960229962603/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l137 : logLo 137 MP = (12594484266051/2560000000000 : Rat) :=
  certified_log 137 7268 (12594484266051/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l139 : logLo 139 MP = (50523497972067/10240000000000 : Rat) :=
  certified_log 139 7289 (50523497972067/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l149 : logLo 149 MP = (1601169986493/320000000000 : Rat) :=
  certified_log 149 7392 (1601169986493/320000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l151 : logLo 151 MP = (12844017250959/2560000000000 : Rat) :=
  certified_log 151 7412 (12844017250959/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l157 : logLo 157 MP = (51771162896607/10240000000000 : Rat) :=
  certified_log 157 7469 (51771162896607/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l163 : logLo 163 MP = (2086373012703/409600000000 : Rat) :=
  certified_log 163 7525 (2086373012703/409600000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l167 : logLo 167 MP = (1310048170767/256000000000 : Rat) :=
  certified_log 167 7560 (1310048170767/256000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l173 : logLo 173 MP = (52769294836239/10240000000000 : Rat) :=
  certified_log 173 7613 (52769294836239/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l179 : logLo 179 MP = (53115868426389/10240000000000 : Rat) :=
  certified_log 179 7663 (53115868426389/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l181 : logLo 181 MP = (53226771975237/10240000000000 : Rat) :=
  certified_log 181 7679 (53226771975237/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l191 : logLo 191 MP = (53781289719477/10240000000000 : Rat) :=
  certified_log 191 7759 (53781289719477/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l193 : logLo 193 MP = (26942630898261/5120000000000 : Rat) :=
  certified_log 193 7774 (26942630898261/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l197 : logLo 197 MP = (13523301487653/2560000000000 : Rat) :=
  certified_log 197 7804 (13523301487653/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l199 : logLo 199 MP = (54197178027657/10240000000000 : Rat) :=
  certified_log 199 7819 (54197178027657/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l211 : logLo 211 MP = (27400108037259/5120000000000 : Rat) :=
  certified_log 211 7906 (27400108037259/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l223 : logLo 223 MP = (13842149190591/2560000000000 : Rat) :=
  certified_log 223 7988 (13842149190591/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l227 : logLo 227 MP = (27774407514621/5120000000000 : Rat) :=
  certified_log 227 8014 (27774407514621/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l229 : logLo 229 MP = (55638924162681/10240000000000 : Rat) :=
  certified_log 229 8027 (55638924162681/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l233 : logLo 233 MP = (13953052739439/2560000000000 : Rat) :=
  certified_log 233 8052 (13953052739439/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l239 : logLo 239 MP = (5607560688627/1024000000000 : Rat) :=
  certified_log 239 8090 (5607560688627/1024000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l241 : logLo 241 MP = (28079392273953/5120000000000 : Rat) :=
  certified_log 241 8102 (28079392273953/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l251 : logLo 251 MP = (28287336428043/5120000000000 : Rat) :=
  certified_log 251 8162 (28287336428043/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l257 : logLo 257 MP = (56817274369191/10240000000000 : Rat) :=
  certified_log 257 8197 (56817274369191/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l263 : logLo 263 MP = (57052944410493/10240000000000 : Rat) :=
  certified_log 263 8231 (57052944410493/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l269 : logLo 269 MP = (11457722890359/2048000000000 : Rat) :=
  certified_log 269 8265 (11457722890359/2048000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l271 : logLo 271 MP = (14341215160407/2560000000000 : Rat) :=
  certified_log 271 8276 (14341215160407/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l277 : logLo 277 MP = (14396666934831/2560000000000 : Rat) :=
  certified_log 277 8308 (14396666934831/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l281 : logLo 281 MP = (57732228647187/10240000000000 : Rat) :=
  certified_log 281 8329 (57732228647187/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l283 : logLo 283 MP = (2890423741851/512000000000 : Rat) :=
  certified_log 283 8340 (2890423741851/512000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l293 : logLo 293 MP = (58161979898973/10240000000000 : Rat) :=
  certified_log 293 8391 (58161979898973/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l307 : logLo 307 MP = (2932012572669/512000000000 : Rat) :=
  certified_log 307 8460 (2932012572669/512000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l311 : logLo 311 MP = (58771949417637/10240000000000 : Rat) :=
  certified_log 311 8479 (58771949417637/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l313 : logLo 313 MP = (7354291582983/1280000000000 : Rat) :=
  certified_log 313 8488 (7354291582983/1280000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l317 : logLo 317 MP = (58966030628121/10240000000000 : Rat) :=
  certified_log 317 8507 (58966030628121/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l331 : logLo 331 MP = (59409644823513/10240000000000 : Rat) :=
  certified_log 331 8571 (59409644823513/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l337 : logLo 337 MP = (29798397281097/5120000000000 : Rat) :=
  certified_log 337 8598 (29798397281097/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l347 : logLo 347 MP = (59894847849723/10240000000000 : Rat) :=
  certified_log 347 8641 (59894847849723/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l349 : logLo 349 MP = (59950299624147/10240000000000 : Rat) :=
  certified_log 349 8649 (59950299624147/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l353 : logLo 353 MP = (30034067322399/5120000000000 : Rat) :=
  certified_log 353 8666 (30034067322399/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l359 : logLo 359 MP = (60241421439873/10240000000000 : Rat) :=
  certified_log 359 8691 (60241421439873/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l367 : logLo 367 MP = (15117540002343/2560000000000 : Rat) :=
  certified_log 367 8724 (15117540002343/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l373 : logLo 373 MP = (15159128833161/2560000000000 : Rat) :=
  certified_log 373 8748 (15159128833161/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l379 : logLo 379 MP = (60795939184113/10240000000000 : Rat) :=
  certified_log 379 8771 (60795939184113/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l383 : logLo 383 MP = (60906842732961/10240000000000 : Rat) :=
  certified_log 383 8787 (60906842732961/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l389 : logLo 389 MP = (6106626658443/1024000000000 : Rat) :=
  certified_log 389 8810 (6106626658443/1024000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l397 : logLo 397 MP = (1531855268463/256000000000 : Rat) :=
  certified_log 397 8840 (1531855268463/256000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l401 : logLo 401 MP = (30685625671881/5120000000000 : Rat) :=
  certified_log 401 8854 (30685625671881/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l409 : logLo 409 MP = (15394798874463/2560000000000 : Rat) :=
  certified_log 409 8884 (15394798874463/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l419 : logLo 419 MP = (61821797010957/10240000000000 : Rat) :=
  certified_log 419 8919 (61821797010957/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l421 : logLo 421 MP = (30935158656789/5120000000000 : Rat) :=
  certified_log 421 8926 (30935158656789/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l431 : logLo 431 MP = (62112918826683/10240000000000 : Rat) :=
  certified_log 431 8961 (62112918826683/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l433 : logLo 433 MP = (7770179891163/1280000000000 : Rat) :=
  certified_log 433 8968 (7770179891163/1280000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l439 : logLo 439 MP = (15575017141341/2560000000000 : Rat) :=
  certified_log 439 8988 (15575017141341/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l443 : logLo 443 MP = (31198554585303/5120000000000 : Rat) :=
  certified_log 443 9002 (31198554585303/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l449 : logLo 449 MP = (31267869303333/5120000000000 : Rat) :=
  certified_log 449 9022 (31267869303333/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l457 : logLo 457 MP = (7839494609193/1280000000000 : Rat) :=
  certified_log 457 9048 (7839494609193/1280000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l461 : logLo 461 MP = (3139956726759/512000000000 : Rat) :=
  certified_log 461 9060 (3139956726759/512000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l463 : logLo 463 MP = (62847654837801/10240000000000 : Rat) :=
  certified_log 463 9067 (62847654837801/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l467 : logLo 467 MP = (1573444099281/256000000000 : Rat) :=
  certified_log 467 9080 (1573444099281/256000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l479 : logLo 479 MP = (63194228427951/10240000000000 : Rat) :=
  certified_log 479 9117 (63194228427951/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l487 : logLo 487 MP = (31683757611513/5120000000000 : Rat) :=
  certified_log 487 9142 (31683757611513/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l491 : logLo 491 MP = (31725346442331/5120000000000 : Rat) :=
  certified_log 491 9154 (31725346442331/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l499 : logLo 499 MP = (31808524103967/5120000000000 : Rat) :=
  certified_log 499 9178 (31808524103967/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l503 : logLo 503 MP = (63693294397767/10240000000000 : Rat) :=
  certified_log 503 9189 (63693294397767/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l509 : logLo 509 MP = (63818060890221/10240000000000 : Rat) :=
  certified_log 509 9207 (63818060890221/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l521 : logLo 521 MP = (64053730931523/10240000000000 : Rat) :=
  certified_log 521 9241 (64053730931523/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l523 : logLo 523 MP = (64095319762341/10240000000000 : Rat) :=
  certified_log 523 9247 (64095319762341/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l541 : logLo 541 MP = (64441893352491/10240000000000 : Rat) :=
  certified_log 541 9297 (64441893352491/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l547 : logLo 547 MP = (64552796901339/10240000000000 : Rat) :=
  certified_log 547 9313 (64552796901339/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l557 : logLo 557 MP = (3236997332001/512000000000 : Rat) :=
  certified_log 557 9340 (3236997332001/512000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l563 : logLo 563 MP = (16212712547217/2560000000000 : Rat) :=
  certified_log 563 9356 (16212712547217/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l569 : logLo 569 MP = (64954822265913/10240000000000 : Rat) :=
  certified_log 569 9371 (64954822265913/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l571 : logLo 571 MP = (64996411096731/10240000000000 : Rat) :=
  certified_log 571 9377 (64996411096731/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l577 : logLo 577 MP = (4068773948361/640000000000 : Rat) :=
  certified_log 577 9392 (4068773948361/640000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l587 : logLo 587 MP = (65273669968851/10240000000000 : Rat) :=
  certified_log 587 9417 (65273669968851/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l593 : logLo 593 MP = (8172205255737/1280000000000 : Rat) :=
  certified_log 593 9432 (8172205255737/1280000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l599 : logLo 599 MP = (65481614122941/10240000000000 : Rat) :=
  certified_log 599 9447 (65481614122941/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l601 : logLo 601 MP = (16379067870489/2560000000000 : Rat) :=
  certified_log 601 9452 (16379067870489/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l607 : logLo 607 MP = (65620243559001/10240000000000 : Rat) :=
  certified_log 607 9467 (65620243559001/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l613 : logLo 613 MP = (65717284164243/10240000000000 : Rat) :=
  certified_log 613 9481 (65717284164243/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l617 : logLo 617 MP = (65786598882273/10240000000000 : Rat) :=
  certified_log 617 9491 (65786598882273/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l619 : logLo 619 MP = (8227657030161/1280000000000 : Rat) :=
  certified_log 619 9496 (8227657030161/1280000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l631 : logLo 631 MP = (16503834362943/2560000000000 : Rat) :=
  certified_log 631 9524 (16503834362943/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l641 : logLo 641 MP = (66174761303241/10240000000000 : Rat) :=
  certified_log 641 9547 (66174761303241/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l643 : logLo 643 MP = (4138088666391/640000000000 : Rat) :=
  certified_log 643 9552 (4138088666391/640000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l647 : logLo 647 MP = (66271801908483/10240000000000 : Rat) :=
  certified_log 647 9561 (66271801908483/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l653 : logLo 653 MP = (2654753700549/409600000000 : Rat) :=
  certified_log 653 9575 (2654753700549/409600000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l659 : logLo 659 MP = (16614737911791/2560000000000 : Rat) :=
  certified_log 659 9588 (16614737911791/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l661 : logLo 661 MP = (66493609006179/10240000000000 : Rat) :=
  certified_log 661 9593 (66493609006179/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l673 : logLo 673 MP = (66673827273057/10240000000000 : Rat) :=
  certified_log 673 9619 (66673827273057/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l677 : logLo 677 MP = (16684052629821/2560000000000 : Rat) :=
  certified_log 677 9628 (16684052629821/2560000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l683 : logLo 683 MP = (66826319652723/10240000000000 : Rat) :=
  certified_log 683 9641 (66826319652723/10240000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l691 : logLo 691 MP = (33472077336687/5120000000000 : Rat) :=
  certified_log 691 9658 (33472077336687/5120000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem l701 : logLo 701 MP = (838708088163/128000000000 : Rat) :=
  certified_log 701 9680 (838708088163/128000000000 : Rat) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem entries_eq : logEntries primes = entries :=
  certified_entry l2 (certified_entry l3 (certified_entry l5 (certified_entry l7 (certified_entry l11 (certified_entry l13 (certified_entry l17 (certified_entry l19 (certified_entry l23 (certified_entry l29 (certified_entry l31 (certified_entry l37 (certified_entry l41 (certified_entry l43 (certified_entry l47 (certified_entry l53 (certified_entry l59 (certified_entry l61 (certified_entry l67 (certified_entry l71 (certified_entry l73 (certified_entry l79 (certified_entry l83 (certified_entry l89 (certified_entry l97 (certified_entry l101 (certified_entry l103 (certified_entry l107 (certified_entry l109 (certified_entry l113 (certified_entry l127 (certified_entry l131 (certified_entry l137 (certified_entry l139 (certified_entry l149 (certified_entry l151 (certified_entry l157 (certified_entry l163 (certified_entry l167 (certified_entry l173 (certified_entry l179 (certified_entry l181 (certified_entry l191 (certified_entry l193 (certified_entry l197 (certified_entry l199 (certified_entry l211 (certified_entry l223 (certified_entry l227 (certified_entry l229 (certified_entry l233 (certified_entry l239 (certified_entry l241 (certified_entry l251 (certified_entry l257 (certified_entry l263 (certified_entry l269 (certified_entry l271 (certified_entry l277 (certified_entry l281 (certified_entry l283 (certified_entry l293 (certified_entry l307 (certified_entry l311 (certified_entry l313 (certified_entry l317 (certified_entry l331 (certified_entry l337 (certified_entry l347 (certified_entry l349 (certified_entry l353 (certified_entry l359 (certified_entry l367 (certified_entry l373 (certified_entry l379 (certified_entry l383 (certified_entry l389 (certified_entry l397 (certified_entry l401 (certified_entry l409 (certified_entry l419 (certified_entry l421 (certified_entry l431 (certified_entry l433 (certified_entry l439 (certified_entry l443 (certified_entry l449 (certified_entry l457 (certified_entry l461 (certified_entry l463 (certified_entry l467 (certified_entry l479 (certified_entry l487 (certified_entry l491 (certified_entry l499 (certified_entry l503 (certified_entry l509 (certified_entry l521 (certified_entry l523 (certified_entry l541 (certified_entry l547 (certified_entry l557 (certified_entry l563 (certified_entry l569 (certified_entry l571 (certified_entry l577 (certified_entry l587 (certified_entry l593 (certified_entry l599 (certified_entry l601 (certified_entry l607 (certified_entry l613 (certified_entry l617 (certified_entry l619 (certified_entry l631 (certified_entry l641 (certified_entry l643 (certified_entry l647 (certified_entry l653 (certified_entry l659 (certified_entry l661 (certified_entry l673 (certified_entry l677 (certified_entry l683 (certified_entry l691 (certified_entry l701 (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end FM06.C13.Table705
