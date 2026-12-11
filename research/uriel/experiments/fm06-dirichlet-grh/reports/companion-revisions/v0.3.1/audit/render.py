from pathlib import Path
import sys,json,math,pymupdf
from PIL import Image,ImageOps,ImageDraw
p=Path(sys.argv[1]);output=Path(sys.argv[2]);output.mkdir(parents=True,exist_ok=True)
doc=pymupdf.open(p)
summ=[]
for i,page in enumerate(doc,1):
 pix=page.get_pixmap(matrix=pymupdf.Matrix(1.07,1.07),alpha=False);img=Image.frombytes('RGB',[pix.width,pix.height],pix.samples)
 img.save(output/f'{i:02d}.png')
 words=page.get_text('words');out=[w[4] for w in words if w[0]<0 or w[1]<0 or w[2]>page.rect.width+.2 or w[3]>page.rect.height+.2]
 assert not out and words,(i,out)
 summ.append({'page':i,'words':len(words),'external_links':len([l for l in page.get_links() if l.get('uri')]),'text_outside_page':len(out)})
for start in range(0,len(doc),6):
 width,height=340,465
 sheet=Image.new('RGB',(width*3,height*2),'#dce1e3')
 for j in range(min(6,len(doc)-start)):
  im=Image.open(output/f'{start+j+1:02d}.png');im.thumbnail((width-10,height-22));x,y=(j%3)*width,(j//3)*height;sheet.paste(im,(x+5,y+17));ImageDraw.Draw(sheet).text((x+7,y+2),str(start+j+1),fill='black')
 sheet.save(output/f'sheet-{start//6}.jpg',quality=88)
(output/'layout.json').write_text(json.dumps({'pdf_pages':len(doc),'metadata':doc.metadata,'pages':summ},indent=2)+'\n')
