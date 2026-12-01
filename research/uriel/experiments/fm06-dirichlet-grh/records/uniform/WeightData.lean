import WeightTable
namespace W03Uniform.WeightData
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
def entries : List PE := [⟨2,(6931471803/10000000000 : Rat),(4440474127/6400000000 : Rat)⟩, ⟨3,(11249778736269/10240000000000 : Rat),(21985762141/20000000000 : Rat)⟩, ⟨5,(16476108475731/10240000000000 : Rat),(128773749683/80000000000 : Rat)⟩, ⟨7,(9960524980911/5120000000000 : Rat),(2490997681/1280000000 : Rat)⟩, ⟨11,(12275636563113/5120000000000 : Rat),(383721947121/160000000000 : Rat)⟩, ⟨13,(26263346661567/10240000000000 : Rat),(41047309613/16000000000 : Rat)⟩, ⟨17,(5801641899111/2048000000000 : Rat),(226680788971/80000000000 : Rat)⟩, ⟨19,(30144970871247/10240000000000 : Rat),(9422469489/3200000000 : Rat)⟩, ⟨23,(4013322173937/1280000000000 : Rat),(501773576351/160000000000 : Rat)⟩, ⟨29,(17238570374061/5120000000000 : Rat),(21552545153/6400000000 : Rat)⟩, ⟨31,(35163356456619/10240000000000 : Rat),(274767874639/80000000000 : Rat)⟩, ⟨37,(18486235298601/5120000000000 : Rat),(115560631549/32000000000 : Rat)⟩, ⟨41,(19013027155629/5120000000000 : Rat),(594265403289/160000000000 : Rat)⟩, ⟨43,(9627814334367/2560000000000 : Rat),(601846700579/160000000000 : Rat)⟩, ⟨47,(39419280143661/10240000000000 : Rat),(77004319617/20000000000 : Rat)⟩, ⟨53,(8130616424919/2048000000000 : Rat),(317656356451/80000000000 : Rat)⟩, ⟨59,(41748254669469/10240000000000 : Rat),(81553097991/20000000000 : Rat)⟩, ⟨61,(42094828259619/10240000000000 : Rat),(328919998139/80000000000 : Rat)⟩, ⟨67,(43051371368433/10240000000000 : Rat),(168196495591/40000000000 : Rat)⟩, ⟨71,(43647477943491/10240000000000 : Rat),(341050073803/80000000000 : Rat)⟩, ⟨73,(21965834143707/5120000000000 : Rat),(686540621733/160000000000 : Rat)⟩, ⟨79,(8948530097673/2048000000000 : Rat),(87401527329/20000000000 : Rat)⟩, ⟨83,(353505061953/80000000000 : Rat),(707118428663/160000000000 : Rat)⟩, ⟨89,(45962589525693/10240000000000 : Rat),(89784220763/20000000000 : Rat)⟩, ⟨97,(23421443222337/5120000000000 : Rat),(732028405473/160000000000 : Rat)⟩, ⟨101,(23629387376427/5120000000000 : Rat),(738526660293/160000000000 : Rat)⟩, ⟨103,(23726427981669/5120000000000 : Rat),(741559179209/160000000000 : Rat)⟩, ⟨107,(47847949856109/10240000000000 : Rat),(93466565161/20000000000 : Rat)⟩, ⟨109,(4803509959479/1024000000000 : Rat),(750656735957/160000000000 : Rat)⟩, ⟨113,(48402467600349/10240000000000 : Rat),(94549607631/20000000000 : Rat)⟩, ⟨127,(12400403055567/2560000000000 : Rat),(775133495779/160000000000 : Rat)⟩, ⟨131,(24960229962603/5120000000000 : Rat),(780115491141/160000000000 : Rat)⟩, ⟨137,(12594484266051/2560000000000 : Rat),(787263571443/160000000000 : Rat)⟩, ⟨139,(50523497972067/10240000000000 : Rat),(78953796063/16000000000 : Rat)⟩, ⟨149,(1601169986493/320000000000 : Rat),(800693298071/160000000000 : Rat)⟩, ⟨151,(12844017250959/2560000000000 : Rat),(802859383011/160000000000 : Rat)⟩, ⟨157,(51771162896607/10240000000000 : Rat),(80903272509/16000000000 : Rat)⟩, ⟨163,(2086373012703/409600000000 : Rat),(407548881461/80000000000 : Rat)⟩, ⟨167,(1310048170767/256000000000 : Rat),(818888411567/160000000000 : Rat)⟩, ⟨173,(52769294836239/10240000000000 : Rat),(412314268329/80000000000 : Rat)⟩, ⟨179,(53115868426389/10240000000000 : Rat),(51877734313/10000000000 : Rat)⟩, ⟨181,(53226771975237/10240000000000 : Rat),(324912741/62500000 : Rat)⟩, ⟨191,(53781289719477/10240000000000 : Rat),(10505511959/2000000000 : Rat)⟩, ⟨193,(26942630898261/5120000000000 : Rat),(33682620817/6400000000 : Rat)⟩, ⟨197,(13523301487653/2560000000000 : Rat),(169062929567/32000000000 : Rat)⟩, ⟨199,(54197178027657/10240000000000 : Rat),(42346960577/8000000000 : Rat)⟩, ⟨211,(27400108037259/5120000000000 : Rat),(856361681029/160000000000 : Rat)⟩, ⟨223,(13842149190591/2560000000000 : Rat),(865242629283/160000000000 : Rat)⟩, ⟨227,(27774407514621/5120000000000 : Rat),(173611707941/32000000000 : Rat)⟩, ⟨229,(55638924162681/10240000000000 : Rat),(217366623729/40000000000 : Rat)⟩, ⟨233,(13953052739439/2560000000000 : Rat),(872174101091/160000000000 : Rat)⟩, ⟨239,(5607560688627/1024000000000 : Rat),(876289662477/160000000000 : Rat)⟩, ⟨241,(28079392273953/5120000000000 : Rat),(877589313441/160000000000 : Rat)⟩, ⟨251,(28287336428043/5120000000000 : Rat),(884087568261/160000000000 : Rat)⟩, ⟨257,(56817274369191/10240000000000 : Rat),(443939108453/80000000000 : Rat)⟩, ⟨263,(57052944410493/10240000000000 : Rat),(111445070163/20000000000 : Rat)⟩, ⟨269,(11457722890359/2048000000000 : Rat),(447621452851/80000000000 : Rat)⟩, ⟨271,(14341215160407/2560000000000 : Rat),(896434252419/160000000000 : Rat)⟩, ⟨277,(14396666934831/2560000000000 : Rat),(899899988323/160000000000 : Rat)⟩, ⟨281,(57732228647187/10240000000000 : Rat),(90217437751/16000000000 : Rat)⟩, ⟨283,(2890423741851/512000000000 : Rat),(903365724227/160000000000 : Rat)⟩, ⟨293,(58161979898973/10240000000000 : Rat),(113611155103/20000000000 : Rat)⟩, ⟨307,(2932012572669/512000000000 : Rat),(916362233867/160000000000 : Rat)⟩, ⟨311,(58771949417637/10240000000000 : Rat),(5740125091/1000000000 : Rat)⟩, ⟨313,(7354291582983/1280000000000 : Rat),(919394752783/160000000000 : Rat)⟩, ⟨317,(58966030628121/10240000000000 : Rat),(230363133369/40000000000 : Rat)⟩, ⟨331,(59409644823513/10240000000000 : Rat),(232096001321/40000000000 : Rat)⟩, ⟨337,(29798397281097/5120000000000 : Rat),(931308219953/160000000000 : Rat)⟩, ⟨347,(59894847849723/10240000000000 : Rat),(467982651287/80000000000 : Rat)⟩, ⟨349,(59950299624147/10240000000000 : Rat),(18736634731/3200000000 : Rat)⟩, ⟨353,(30034067322399/5120000000000 : Rat),(938672908749/160000000000 : Rat)⟩, ⟨359,(60241421439873/10240000000000 : Rat),(235345128731/40000000000 : Rat)⟩, ⟨367,(15117540002343/2560000000000 : Rat),(37798182203/6400000000 : Rat)⟩, ⟨373,(15159128833161/2560000000000 : Rat),(947553857003/160000000000 : Rat)⟩, ⟨379,(60795939184113/10240000000000 : Rat),(237511213671/40000000000 : Rat)⟩, ⟨383,(60906842732961/10240000000000 : Rat),(237944430659/40000000000 : Rat)⟩, ⟨389,(6106626658443/1024000000000 : Rat),(954268720317/160000000000 : Rat)⟩, ⟨397,(1531855268463/256000000000 : Rat),(957517847727/160000000000 : Rat)⟩, ⟨401,(30685625671881/5120000000000 : Rat),(191806821437/32000000000 : Rat)⟩, ⟨409,(15394798874463/2560000000000 : Rat),(192456646919/32000000000 : Rat)⟩, ⟨419,(61821797010957/10240000000000 : Rat),(24151847081/4000000000 : Rat)⟩, ⟨421,(30935158656789/5120000000000 : Rat),(966832012969/160000000000 : Rat)⟩, ⟨431,(62112918826683/10240000000000 : Rat),(485311330807/80000000000 : Rat)⟩, ⟨433,(7770179891163/1280000000000 : Rat),(971380791343/160000000000 : Rat)⟩, ⟨439,(15575017141341/2560000000000 : Rat),(973546876283/160000000000 : Rat)⟩, ⟨443,(31198554585303/5120000000000 : Rat),(975063135741/160000000000 : Rat)⟩, ⟨449,(31267869303333/5120000000000 : Rat),(977229220681/160000000000 : Rat)⟩, ⟨457,(7839494609193/1280000000000 : Rat),(980045131103/160000000000 : Rat)⟩, ⟨461,(3139956726759/512000000000 : Rat),(981344782067/160000000000 : Rat)⟩, ⟨463,(62847654837801/10240000000000 : Rat),(245525727949/40000000000 : Rat)⟩, ⟨467,(1573444099281/256000000000 : Rat),(983510867007/160000000000 : Rat)⟩, ⟨479,(63194228427951/10240000000000 : Rat),(493759062073/80000000000 : Rat)⟩, ⟨487,(31683757611513/5120000000000 : Rat),(990225730321/160000000000 : Rat)⟩, ⟨491,(31725346442331/5120000000000 : Rat),(198305076257/32000000000 : Rat)⟩, ⟨499,(31808524103967/5120000000000 : Rat),(994124683213/160000000000 : Rat)⟩, ⟨503,(63693294397767/10240000000000 : Rat),(99531602993/16000000000 : Rat)⟩, ⟨509,(63818060890221/10240000000000 : Rat),(124658188297/20000000000 : Rat)⟩, ⟨521,(64053730931523/10240000000000 : Rat),(500473925387/80000000000 : Rat)⟩, ⟨523,(64095319762341/10240000000000 : Rat),(31299927383/5000000000 : Rat)⟩, ⟨541,(64441893352491/10240000000000 : Rat),(503506444303/80000000000 : Rat)⟩, ⟨547,(64552796901339/10240000000000 : Rat),(504372878279/80000000000 : Rat)⟩, ⟨557,(3236997332001/512000000000 : Rat),(1011669971227/160000000000 : Rat)⟩, ⟨563,(16212712547217/2560000000000 : Rat),(1013402839179/160000000000 : Rat)⟩, ⟨569,(64954822265913/10240000000000 : Rat),(253756850721/40000000000 : Rat)⟩, ⟨571,(64996411096731/10240000000000 : Rat),(507838614183/80000000000 : Rat)⟩, ⟨577,(4068773948361/640000000000 : Rat),(1017301792071/160000000000 : Rat)⟩, ⟨587,(65273669968851/10240000000000 : Rat),(510004699123/80000000000 : Rat)⟩, ⟨593,(8172205255737/1280000000000 : Rat),(1021633961951/160000000000 : Rat)⟩, ⟨599,(65481614122941/10240000000000 : Rat),(127907315707/20000000000 : Rat)⟩, ⟨601,(16379067870489/2560000000000 : Rat),(1023800046891/160000000000 : Rat)⟩, ⟨607,(65620243559001/10240000000000 : Rat),(256356152649/40000000000 : Rat)⟩, ⟨613,(65717284164243/10240000000000 : Rat),(513470435027/80000000000 : Rat)⟩, ⟨617,(65786598882273/10240000000000 : Rat),(257005978131/40000000000 : Rat)⟩, ⟨619,(8227657030161/1280000000000 : Rat),(1028565433759/160000000000 : Rat)⟩, ⟨631,(16503834362943/2560000000000 : Rat),(41263918107/6400000000 : Rat)⟩, ⟨641,(66174761303241/10240000000000 : Rat),(258522237589/40000000000 : Rat)⟩, ⟨643,(4138088666391/640000000000 : Rat),(1034630471591/160000000000 : Rat)⟩, ⟨647,(66271801908483/10240000000000 : Rat),(517802604907/80000000000 : Rat)⟩, ⟨653,(2654753700549/409600000000 : Rat),(129640183659/20000000000 : Rat)⟩, ⟨659,(16614737911791/2560000000000 : Rat),(1038529424483/160000000000 : Rat)⟩, ⟨661,(66493609006179/10240000000000 : Rat),(519535472859/80000000000 : Rat)⟩, ⟨673,(66673827273057/10240000000000 : Rat),(52094342807/8000000000 : Rat)⟩, ⟨677,(16684052629821/2560000000000 : Rat),(1042861594363/160000000000 : Rat)⟩, ⟨683,(66826319652723/10240000000000 : Rat),(522134774787/80000000000 : Rat)⟩, ⟨691,(33472077336687/5120000000000 : Rat),(1046110721773/160000000000 : Rat)⟩]
theorem hi2 : logHi 2 MP = (4440474127/6400000000 : Rat) :=
  hi_bits (certified_bits 2 MP 1024 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi3 : logHi 3 MP = (21985762141/20000000000 : Rat) :=
  hi_bits (certified_bits 3 MP 1623 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi5 : logHi 5 MP = (128773749683/80000000000 : Rat) :=
  hi_bits (certified_bits 5 MP 2377 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi7 : logHi 7 MP = (2490997681/1280000000 : Rat) :=
  hi_bits (certified_bits 7 MP 2874 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi11 : logHi 11 MP = (383721947121/160000000000 : Rat) :=
  hi_bits (certified_bits 11 MP 3542 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi13 : logHi 13 MP = (41047309613/16000000000 : Rat) :=
  hi_bits (certified_bits 13 MP 3789 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi17 : logHi 17 MP = (226680788971/80000000000 : Rat) :=
  hi_bits (certified_bits 17 MP 4185 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi19 : logHi 19 MP = (9422469489/3200000000 : Rat) :=
  hi_bits (certified_bits 19 MP 4349 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi23 : logHi 23 MP = (501773576351/160000000000 : Rat) :=
  hi_bits (certified_bits 23 MP 4632 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi29 : logHi 29 MP = (21552545153/6400000000 : Rat) :=
  hi_bits (certified_bits 29 MP 4974 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi31 : logHi 31 MP = (274767874639/80000000000 : Rat) :=
  hi_bits (certified_bits 31 MP 5073 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi37 : logHi 37 MP = (115560631549/32000000000 : Rat) :=
  hi_bits (certified_bits 37 MP 5334 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi41 : logHi 41 MP = (594265403289/160000000000 : Rat) :=
  hi_bits (certified_bits 41 MP 5486 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi43 : logHi 43 MP = (601846700579/160000000000 : Rat) :=
  hi_bits (certified_bits 43 MP 5556 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi47 : logHi 47 MP = (77004319617/20000000000 : Rat) :=
  hi_bits (certified_bits 47 MP 5687 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi53 : logHi 53 MP = (317656356451/80000000000 : Rat) :=
  hi_bits (certified_bits 53 MP 5865 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi59 : logHi 59 MP = (81553097991/20000000000 : Rat) :=
  hi_bits (certified_bits 59 MP 6023 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi61 : logHi 61 MP = (328919998139/80000000000 : Rat) :=
  hi_bits (certified_bits 61 MP 6073 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi67 : logHi 67 MP = (168196495591/40000000000 : Rat) :=
  hi_bits (certified_bits 67 MP 6211 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi71 : logHi 71 MP = (341050073803/80000000000 : Rat) :=
  hi_bits (certified_bits 71 MP 6297 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi73 : logHi 73 MP = (686540621733/160000000000 : Rat) :=
  hi_bits (certified_bits 73 MP 6338 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi79 : logHi 79 MP = (87401527329/20000000000 : Rat) :=
  hi_bits (certified_bits 79 MP 6455 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi83 : logHi 83 MP = (707118428663/160000000000 : Rat) :=
  hi_bits (certified_bits 83 MP 6528 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi89 : logHi 89 MP = (89784220763/20000000000 : Rat) :=
  hi_bits (certified_bits 89 MP 6631 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi97 : logHi 97 MP = (732028405473/160000000000 : Rat) :=
  hi_bits (certified_bits 97 MP 6758 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi101 : logHi 101 MP = (738526660293/160000000000 : Rat) :=
  hi_bits (certified_bits 101 MP 6818 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi103 : logHi 103 MP = (741559179209/160000000000 : Rat) :=
  hi_bits (certified_bits 103 MP 6846 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi107 : logHi 107 MP = (93466565161/20000000000 : Rat) :=
  hi_bits (certified_bits 107 MP 6903 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi109 : logHi 109 MP = (750656735957/160000000000 : Rat) :=
  hi_bits (certified_bits 109 MP 6930 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi113 : logHi 113 MP = (94549607631/20000000000 : Rat) :=
  hi_bits (certified_bits 113 MP 6983 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi127 : logHi 127 MP = (775133495779/160000000000 : Rat) :=
  hi_bits (certified_bits 127 MP 7156 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi131 : logHi 131 MP = (780115491141/160000000000 : Rat) :=
  hi_bits (certified_bits 131 MP 7202 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi137 : logHi 137 MP = (787263571443/160000000000 : Rat) :=
  hi_bits (certified_bits 137 MP 7268 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi139 : logHi 139 MP = (78953796063/16000000000 : Rat) :=
  hi_bits (certified_bits 139 MP 7289 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi149 : logHi 149 MP = (800693298071/160000000000 : Rat) :=
  hi_bits (certified_bits 149 MP 7392 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi151 : logHi 151 MP = (802859383011/160000000000 : Rat) :=
  hi_bits (certified_bits 151 MP 7412 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi157 : logHi 157 MP = (80903272509/16000000000 : Rat) :=
  hi_bits (certified_bits 157 MP 7469 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi163 : logHi 163 MP = (407548881461/80000000000 : Rat) :=
  hi_bits (certified_bits 163 MP 7525 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi167 : logHi 167 MP = (818888411567/160000000000 : Rat) :=
  hi_bits (certified_bits 167 MP 7560 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi173 : logHi 173 MP = (412314268329/80000000000 : Rat) :=
  hi_bits (certified_bits 173 MP 7613 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi179 : logHi 179 MP = (51877734313/10000000000 : Rat) :=
  hi_bits (certified_bits 179 MP 7663 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi181 : logHi 181 MP = (324912741/62500000 : Rat) :=
  hi_bits (certified_bits 181 MP 7679 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi191 : logHi 191 MP = (10505511959/2000000000 : Rat) :=
  hi_bits (certified_bits 191 MP 7759 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi193 : logHi 193 MP = (33682620817/6400000000 : Rat) :=
  hi_bits (certified_bits 193 MP 7774 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi197 : logHi 197 MP = (169062929567/32000000000 : Rat) :=
  hi_bits (certified_bits 197 MP 7804 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi199 : logHi 199 MP = (42346960577/8000000000 : Rat) :=
  hi_bits (certified_bits 199 MP 7819 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi211 : logHi 211 MP = (856361681029/160000000000 : Rat) :=
  hi_bits (certified_bits 211 MP 7906 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi223 : logHi 223 MP = (865242629283/160000000000 : Rat) :=
  hi_bits (certified_bits 223 MP 7988 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi227 : logHi 227 MP = (173611707941/32000000000 : Rat) :=
  hi_bits (certified_bits 227 MP 8014 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi229 : logHi 229 MP = (217366623729/40000000000 : Rat) :=
  hi_bits (certified_bits 229 MP 8027 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi233 : logHi 233 MP = (872174101091/160000000000 : Rat) :=
  hi_bits (certified_bits 233 MP 8052 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi239 : logHi 239 MP = (876289662477/160000000000 : Rat) :=
  hi_bits (certified_bits 239 MP 8090 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi241 : logHi 241 MP = (877589313441/160000000000 : Rat) :=
  hi_bits (certified_bits 241 MP 8102 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi251 : logHi 251 MP = (884087568261/160000000000 : Rat) :=
  hi_bits (certified_bits 251 MP 8162 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi257 : logHi 257 MP = (443939108453/80000000000 : Rat) :=
  hi_bits (certified_bits 257 MP 8197 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi263 : logHi 263 MP = (111445070163/20000000000 : Rat) :=
  hi_bits (certified_bits 263 MP 8231 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi269 : logHi 269 MP = (447621452851/80000000000 : Rat) :=
  hi_bits (certified_bits 269 MP 8265 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi271 : logHi 271 MP = (896434252419/160000000000 : Rat) :=
  hi_bits (certified_bits 271 MP 8276 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi277 : logHi 277 MP = (899899988323/160000000000 : Rat) :=
  hi_bits (certified_bits 277 MP 8308 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi281 : logHi 281 MP = (90217437751/16000000000 : Rat) :=
  hi_bits (certified_bits 281 MP 8329 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi283 : logHi 283 MP = (903365724227/160000000000 : Rat) :=
  hi_bits (certified_bits 283 MP 8340 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi293 : logHi 293 MP = (113611155103/20000000000 : Rat) :=
  hi_bits (certified_bits 293 MP 8391 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi307 : logHi 307 MP = (916362233867/160000000000 : Rat) :=
  hi_bits (certified_bits 307 MP 8460 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi311 : logHi 311 MP = (5740125091/1000000000 : Rat) :=
  hi_bits (certified_bits 311 MP 8479 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi313 : logHi 313 MP = (919394752783/160000000000 : Rat) :=
  hi_bits (certified_bits 313 MP 8488 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi317 : logHi 317 MP = (230363133369/40000000000 : Rat) :=
  hi_bits (certified_bits 317 MP 8507 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi331 : logHi 331 MP = (232096001321/40000000000 : Rat) :=
  hi_bits (certified_bits 331 MP 8571 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi337 : logHi 337 MP = (931308219953/160000000000 : Rat) :=
  hi_bits (certified_bits 337 MP 8598 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi347 : logHi 347 MP = (467982651287/80000000000 : Rat) :=
  hi_bits (certified_bits 347 MP 8641 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi349 : logHi 349 MP = (18736634731/3200000000 : Rat) :=
  hi_bits (certified_bits 349 MP 8649 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi353 : logHi 353 MP = (938672908749/160000000000 : Rat) :=
  hi_bits (certified_bits 353 MP 8666 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi359 : logHi 359 MP = (235345128731/40000000000 : Rat) :=
  hi_bits (certified_bits 359 MP 8691 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi367 : logHi 367 MP = (37798182203/6400000000 : Rat) :=
  hi_bits (certified_bits 367 MP 8724 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi373 : logHi 373 MP = (947553857003/160000000000 : Rat) :=
  hi_bits (certified_bits 373 MP 8748 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi379 : logHi 379 MP = (237511213671/40000000000 : Rat) :=
  hi_bits (certified_bits 379 MP 8771 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi383 : logHi 383 MP = (237944430659/40000000000 : Rat) :=
  hi_bits (certified_bits 383 MP 8787 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi389 : logHi 389 MP = (954268720317/160000000000 : Rat) :=
  hi_bits (certified_bits 389 MP 8810 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi397 : logHi 397 MP = (957517847727/160000000000 : Rat) :=
  hi_bits (certified_bits 397 MP 8840 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi401 : logHi 401 MP = (191806821437/32000000000 : Rat) :=
  hi_bits (certified_bits 401 MP 8854 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi409 : logHi 409 MP = (192456646919/32000000000 : Rat) :=
  hi_bits (certified_bits 409 MP 8884 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi419 : logHi 419 MP = (24151847081/4000000000 : Rat) :=
  hi_bits (certified_bits 419 MP 8919 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi421 : logHi 421 MP = (966832012969/160000000000 : Rat) :=
  hi_bits (certified_bits 421 MP 8926 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi431 : logHi 431 MP = (485311330807/80000000000 : Rat) :=
  hi_bits (certified_bits 431 MP 8961 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi433 : logHi 433 MP = (971380791343/160000000000 : Rat) :=
  hi_bits (certified_bits 433 MP 8968 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi439 : logHi 439 MP = (973546876283/160000000000 : Rat) :=
  hi_bits (certified_bits 439 MP 8988 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi443 : logHi 443 MP = (975063135741/160000000000 : Rat) :=
  hi_bits (certified_bits 443 MP 9002 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi449 : logHi 449 MP = (977229220681/160000000000 : Rat) :=
  hi_bits (certified_bits 449 MP 9022 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi457 : logHi 457 MP = (980045131103/160000000000 : Rat) :=
  hi_bits (certified_bits 457 MP 9048 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi461 : logHi 461 MP = (981344782067/160000000000 : Rat) :=
  hi_bits (certified_bits 461 MP 9060 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi463 : logHi 463 MP = (245525727949/40000000000 : Rat) :=
  hi_bits (certified_bits 463 MP 9067 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi467 : logHi 467 MP = (983510867007/160000000000 : Rat) :=
  hi_bits (certified_bits 467 MP 9080 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi479 : logHi 479 MP = (493759062073/80000000000 : Rat) :=
  hi_bits (certified_bits 479 MP 9117 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi487 : logHi 487 MP = (990225730321/160000000000 : Rat) :=
  hi_bits (certified_bits 487 MP 9142 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi491 : logHi 491 MP = (198305076257/32000000000 : Rat) :=
  hi_bits (certified_bits 491 MP 9154 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi499 : logHi 499 MP = (994124683213/160000000000 : Rat) :=
  hi_bits (certified_bits 499 MP 9178 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi503 : logHi 503 MP = (99531602993/16000000000 : Rat) :=
  hi_bits (certified_bits 503 MP 9189 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi509 : logHi 509 MP = (124658188297/20000000000 : Rat) :=
  hi_bits (certified_bits 509 MP 9207 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi521 : logHi 521 MP = (500473925387/80000000000 : Rat) :=
  hi_bits (certified_bits 521 MP 9241 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi523 : logHi 523 MP = (31299927383/5000000000 : Rat) :=
  hi_bits (certified_bits 523 MP 9247 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi541 : logHi 541 MP = (503506444303/80000000000 : Rat) :=
  hi_bits (certified_bits 541 MP 9297 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi547 : logHi 547 MP = (504372878279/80000000000 : Rat) :=
  hi_bits (certified_bits 547 MP 9313 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi557 : logHi 557 MP = (1011669971227/160000000000 : Rat) :=
  hi_bits (certified_bits 557 MP 9340 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi563 : logHi 563 MP = (1013402839179/160000000000 : Rat) :=
  hi_bits (certified_bits 563 MP 9356 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi569 : logHi 569 MP = (253756850721/40000000000 : Rat) :=
  hi_bits (certified_bits 569 MP 9371 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi571 : logHi 571 MP = (507838614183/80000000000 : Rat) :=
  hi_bits (certified_bits 571 MP 9377 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi577 : logHi 577 MP = (1017301792071/160000000000 : Rat) :=
  hi_bits (certified_bits 577 MP 9392 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi587 : logHi 587 MP = (510004699123/80000000000 : Rat) :=
  hi_bits (certified_bits 587 MP 9417 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi593 : logHi 593 MP = (1021633961951/160000000000 : Rat) :=
  hi_bits (certified_bits 593 MP 9432 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi599 : logHi 599 MP = (127907315707/20000000000 : Rat) :=
  hi_bits (certified_bits 599 MP 9447 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi601 : logHi 601 MP = (1023800046891/160000000000 : Rat) :=
  hi_bits (certified_bits 601 MP 9452 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi607 : logHi 607 MP = (256356152649/40000000000 : Rat) :=
  hi_bits (certified_bits 607 MP 9467 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi613 : logHi 613 MP = (513470435027/80000000000 : Rat) :=
  hi_bits (certified_bits 613 MP 9481 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi617 : logHi 617 MP = (257005978131/40000000000 : Rat) :=
  hi_bits (certified_bits 617 MP 9491 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi619 : logHi 619 MP = (1028565433759/160000000000 : Rat) :=
  hi_bits (certified_bits 619 MP 9496 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi631 : logHi 631 MP = (41263918107/6400000000 : Rat) :=
  hi_bits (certified_bits 631 MP 9524 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi641 : logHi 641 MP = (258522237589/40000000000 : Rat) :=
  hi_bits (certified_bits 641 MP 9547 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi643 : logHi 643 MP = (1034630471591/160000000000 : Rat) :=
  hi_bits (certified_bits 643 MP 9552 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi647 : logHi 647 MP = (517802604907/80000000000 : Rat) :=
  hi_bits (certified_bits 647 MP 9561 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi653 : logHi 653 MP = (129640183659/20000000000 : Rat) :=
  hi_bits (certified_bits 653 MP 9575 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi659 : logHi 659 MP = (1038529424483/160000000000 : Rat) :=
  hi_bits (certified_bits 659 MP 9588 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi661 : logHi 661 MP = (519535472859/80000000000 : Rat) :=
  hi_bits (certified_bits 661 MP 9593 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi673 : logHi 673 MP = (52094342807/8000000000 : Rat) :=
  hi_bits (certified_bits 673 MP 9619 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi677 : logHi 677 MP = (1042861594363/160000000000 : Rat) :=
  hi_bits (certified_bits 677 MP 9628 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi683 : logHi 683 MP = (522134774787/80000000000 : Rat) :=
  hi_bits (certified_bits 683 MP 9641 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem hi691 : logHi 691 MP = (1046110721773/160000000000 : Rat) :=
  hi_bits (certified_bits 691 MP 9658 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem table_eq : (primesL.filter (· ≤ 700)).map mkPE = entries := by
  rw [Tables.primes_eq]
  exact pe_cons Tables.l2 hi2 (pe_cons Tables.l3 hi3 (pe_cons Tables.l5 hi5 (pe_cons Tables.l7 hi7 (pe_cons Tables.l11 hi11 (pe_cons Tables.l13 hi13 (pe_cons Tables.l17 hi17 (pe_cons Tables.l19 hi19 (pe_cons Tables.l23 hi23 (pe_cons Tables.l29 hi29 (pe_cons Tables.l31 hi31 (pe_cons Tables.l37 hi37 (pe_cons Tables.l41 hi41 (pe_cons Tables.l43 hi43 (pe_cons Tables.l47 hi47 (pe_cons Tables.l53 hi53 (pe_cons Tables.l59 hi59 (pe_cons Tables.l61 hi61 (pe_cons Tables.l67 hi67 (pe_cons Tables.l71 hi71 (pe_cons Tables.l73 hi73 (pe_cons Tables.l79 hi79 (pe_cons Tables.l83 hi83 (pe_cons Tables.l89 hi89 (pe_cons Tables.l97 hi97 (pe_cons Tables.l101 hi101 (pe_cons Tables.l103 hi103 (pe_cons Tables.l107 hi107 (pe_cons Tables.l109 hi109 (pe_cons Tables.l113 hi113 (pe_cons Tables.l127 hi127 (pe_cons Tables.l131 hi131 (pe_cons Tables.l137 hi137 (pe_cons Tables.l139 hi139 (pe_cons Tables.l149 hi149 (pe_cons Tables.l151 hi151 (pe_cons Tables.l157 hi157 (pe_cons Tables.l163 hi163 (pe_cons Tables.l167 hi167 (pe_cons Tables.l173 hi173 (pe_cons Tables.l179 hi179 (pe_cons Tables.l181 hi181 (pe_cons Tables.l191 hi191 (pe_cons Tables.l193 hi193 (pe_cons Tables.l197 hi197 (pe_cons Tables.l199 hi199 (pe_cons Tables.l211 hi211 (pe_cons Tables.l223 hi223 (pe_cons Tables.l227 hi227 (pe_cons Tables.l229 hi229 (pe_cons Tables.l233 hi233 (pe_cons Tables.l239 hi239 (pe_cons Tables.l241 hi241 (pe_cons Tables.l251 hi251 (pe_cons Tables.l257 hi257 (pe_cons Tables.l263 hi263 (pe_cons Tables.l269 hi269 (pe_cons Tables.l271 hi271 (pe_cons Tables.l277 hi277 (pe_cons Tables.l281 hi281 (pe_cons Tables.l283 hi283 (pe_cons Tables.l293 hi293 (pe_cons Tables.l307 hi307 (pe_cons Tables.l311 hi311 (pe_cons Tables.l313 hi313 (pe_cons Tables.l317 hi317 (pe_cons Tables.l331 hi331 (pe_cons Tables.l337 hi337 (pe_cons Tables.l347 hi347 (pe_cons Tables.l349 hi349 (pe_cons Tables.l353 hi353 (pe_cons Tables.l359 hi359 (pe_cons Tables.l367 hi367 (pe_cons Tables.l373 hi373 (pe_cons Tables.l379 hi379 (pe_cons Tables.l383 hi383 (pe_cons Tables.l389 hi389 (pe_cons Tables.l397 hi397 (pe_cons Tables.l401 hi401 (pe_cons Tables.l409 hi409 (pe_cons Tables.l419 hi419 (pe_cons Tables.l421 hi421 (pe_cons Tables.l431 hi431 (pe_cons Tables.l433 hi433 (pe_cons Tables.l439 hi439 (pe_cons Tables.l443 hi443 (pe_cons Tables.l449 hi449 (pe_cons Tables.l457 hi457 (pe_cons Tables.l461 hi461 (pe_cons Tables.l463 hi463 (pe_cons Tables.l467 hi467 (pe_cons Tables.l479 hi479 (pe_cons Tables.l487 hi487 (pe_cons Tables.l491 hi491 (pe_cons Tables.l499 hi499 (pe_cons Tables.l503 hi503 (pe_cons Tables.l509 hi509 (pe_cons Tables.l521 hi521 (pe_cons Tables.l523 hi523 (pe_cons Tables.l541 hi541 (pe_cons Tables.l547 hi547 (pe_cons Tables.l557 hi557 (pe_cons Tables.l563 hi563 (pe_cons Tables.l569 hi569 (pe_cons Tables.l571 hi571 (pe_cons Tables.l577 hi577 (pe_cons Tables.l587 hi587 (pe_cons Tables.l593 hi593 (pe_cons Tables.l599 hi599 (pe_cons Tables.l601 hi601 (pe_cons Tables.l607 hi607 (pe_cons Tables.l613 hi613 (pe_cons Tables.l617 hi617 (pe_cons Tables.l619 hi619 (pe_cons Tables.l631 hi631 (pe_cons Tables.l641 hi641 (pe_cons Tables.l643 hi643 (pe_cons Tables.l647 hi647 (pe_cons Tables.l653 hi653 (pe_cons Tables.l659 hi659 (pe_cons Tables.l661 hi661 (pe_cons Tables.l673 hi673 (pe_cons Tables.l677 hi677 (pe_cons Tables.l683 hi683 (pe_cons Tables.l691 hi691 (rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end W03Uniform.WeightData
