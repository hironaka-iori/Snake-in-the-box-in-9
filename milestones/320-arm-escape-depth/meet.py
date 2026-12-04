"""Search from each missing reference back to a certified reachable Carlson shape."""
import gzip,json,subprocess,sys,tempfile
from pathlib import Path
from lower import HERE,checked,decode,encode,CSC
def main(floor,limit):
    bank=json.loads((HERE.parent/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    donors=[r for r in bank if r['edges']==96 and r['donor_index'] not in (15,16,17,901)]
    old=HERE/'eight-floor86-incremental.txt.gz'
    with tempfile.TemporaryDirectory() as temp:
        w=Path(temp);src=w/'Meet.cs';exe=w/'meet.exe';inp=w/'incoming';out=w/'out'
        native=(HERE/'Boundary.cs').read_text('ascii').replace('class Boundary {','class Boundary {\n    static HashSet<string> targets=new HashSet<string>();')
        native=native.replace('if(count-1>=goal){','if(targets.Contains(key)){')
        cut=native.index('        // Copy the already closed')
        native=native[:cut]+"""        using(var f=new StreamReader(new GZipStream(File.OpenRead(args[0]),CompressionMode.Decompress))){
            string line;while((line=f.ReadLine())!=null){
                string word=line.Substring(line.LastIndexOf(' ')+1);targets.Add(Pack(word.ToCharArray(),word.Length));
            }
        }
        foreach(string data in File.ReadLines(args[6])){
            string[] cols=data.Split(' ');int[] p=Array.ConvertAll(cols[1].Split(','),int.Parse);
            using(output=new StreamWriter(args[1]+cols[0])){
                paths.Clear();store.Clear();sourceId=-1;saturated=record=false;states=0;
                Add(p,p.Length,"seed");
                for(sourceId=0;sourceId<paths.Count&&!record&&!saturated;sourceId++){Visit(paths[sourceId]);states++;}
                Console.WriteLine(cols[0]+" "+record+" "+saturated+" "+states+" "+paths.Count);
            }
        }
    }
}
"""
        src.write_text(native,encoding='ascii');subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',src],check=True)
        inp.write_text('\n'.join(str(r['donor_index'])+' '+','.join(map(str,r['path'])) for r in donors))
        result=subprocess.check_output(list(map(str,[exe,old,out,8,floor,99,limit,inp])),text=True).splitlines()
        answers={}
        for raw in result:
            name,hit,cap,expanded,seen=raw.split();r=dict(met=(hit=='True'),capped=(cap=='True'),expanded=int(expanded),seen=int(seen));answers[name]=r
            if r['met']:
                allrows=(w/('out'+name)).read_text().splitlines();chain=[];i=len(allrows)-1
                while i>=0:
                    j,op,word=allrows[i].split();chain.append([op,word]);i=int(j)
                r['towards_carlson']=chain[::-1]
        # Record the other half of each meeting certificate.
        wanted={v['towards_carlson'][-1][1] for v in answers.values() if v['met']}
        if wanted:
            nodes={};parents=[];marks=[]
            with gzip.open(old,'rt') as f:
                for i,line in enumerate(f):
                    j,op,word=line.split();parents.append(int(j))
                    if word in wanted:nodes[word]=i
            for word,i in nodes.items():
                while i>=0:marks.append(i);i=parents[i]
            selected=set(marks);decoded={}
            with gzip.open(old,'rt') as f:
                for i,line in enumerate(f):
                    if i in selected:decoded[i]=line.split()[1:]
            for r in answers.values():
                if not r['met']:continue
                i=nodes[r['towards_carlson'][-1][1]];path=[]
                while i>=0:path.append(decoded[i]);i=parents[i]
                r['from_carlson']=path[::-1]
        (HERE/f'eight-meet-floor{floor}-limit{limit}.json').write_text(json.dumps(answers,separators=(',',':'))+'\n')
        print('\n'.join(result),flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
